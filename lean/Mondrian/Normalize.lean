import Mondrian.Grid
import Mondrian.HostCorners
import Mondrian.Matching

/-! Normalize all three axes independently to a cube of side D = n!.
The resulting widths, face coordinates and volumes are exact integers. -/
namespace Mondrian

theorem Grid.fact_pos (n : Nat) : 0 < Grid.fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

namespace Axis

def unitWidth (d : Axis) (D : Nat) (r b : Box) := D * d.width b / d.width r

def left (d : Axis) (D : Nat) (r b : Box) :=
  D * (d.start b - d.start r) / d.width r

theorem width_le {r b : Box} (d : Axis) (i : InHost r b) : d.width b ≤ d.width r := by
  have e := d.bounds i
  unfold stop at e
  omega

end Axis

namespace Layout
open Grid Axis Terminal
variable {r : Box} {bs : List Box}

theorem width_exact (h : Layout r bs) (d : Axis) (b : Box) (hb : b ∈ bs) :
    fact bs.length * d.width b = d.width r * d.unitWidth (fact bs.length) r b :=
  (Nat.mul_div_cancel' (h.factorial_grid d b hb).1).symm

theorem width_divisor (h : Layout r bs) (d : Axis) (b : Box) (hb : b ∈ bs) :
    d.unitWidth (fact bs.length) r b ∣ fact bs.length * fact bs.length := by
  apply Nat.dvd_of_mul_dvd_mul_left (d.width_pos h.positive)
  rw [← h.width_exact d b hb, Nat.mul_comm (d.width r), Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ (h.factorial_grid d b hb).2

private theorem strict_area (h : Layout r bs) (nc : Uncut r bs)
    (d : Axis) (b : Box) (hb : b ∈ bs) : d.area b < d.area r := by
  have split := no_double_span_in_host h nc b hb
  have ei : d.next.width b < d.next.width r ∨ d.prev.width b < d.prev.width r := by
    cases d <;> simp only [next,prev,width] <;> omega
  rcases ei with l|l
  · exact Nat.mul_lt_mul_of_lt_of_le l (d.prev.width_le (h.inside _ hb))
      (d.prev.width_pos h.positive)
  · exact Nat.mul_lt_mul_of_le_of_lt (d.next.width_le (h.inside _ hb)) l
      (d.next.width_pos h.positive)

/-- This is exactly the interval and divisibility condition in the axis generator. -/
theorem admissible_width (h : Layout r bs) (nc : Uncut r bs)
    (d : Axis) (b : Box) (hb : b ∈ bs) :
    let D := fact bs.length
    let w := d.unitWidth D r b
    w ∣ D * D ∧ D / bs.length < w ∧ w ≤ D := by
  have hn : 0 < bs.length := List.length_pos_of_mem hb
  have bound : d.width r < d.width b * bs.length := by
    apply Nat.lt_of_mul_lt_mul_right (a := d.area r)
    have v := h.volume_identity b hb
    rw [d.volume_eq b, d.volume_eq r, ← Nat.mul_assoc, Nat.mul_comm bs.length] at v
    rw [← v]
    exact Nat.mul_lt_mul_of_pos_left (h.strict_area nc d b hb)
      (Nat.mul_pos (d.width_pos (h.inside b hb).1) hn)
  refine ⟨h.width_divisor d b hb, (Nat.div_lt_iff_lt_mul hn).mpr ?_, ?_⟩
  · apply (Nat.mul_lt_mul_left (d.width_pos h.positive)).mp
    rw [← Nat.mul_assoc, ← h.width_exact d b hb, Nat.mul_assoc, Nat.mul_comm (d.width r)]
    exact Nat.mul_lt_mul_of_pos_left bound (fact_pos _)
  · apply (Nat.mul_le_mul_left_iff (d.width_pos h.positive)).mp
    rw [← h.width_exact d b hb, Nat.mul_comm (d.width r)]
    exact Nat.mul_le_mul_left _ (d.width_le (h.inside b hb))

private theorem incoming (h : Layout r bs) (d : Axis) (b : Box)
    (hb : b ∈ bs) (lo : d.start r < d.start b) :
    ∃ a ∈ bs, d.stop a = d.start b := by
  have p := d.width_pos (h.inside b hb).1
  have l := (d.bounds (h.inside _ hb)).2
  have hi : d.start b < d.stop r := by unfold stop at *; omega
  have bal := h.balance d (d.start b) lo hi
  let z := bs.filter (fun a => decide (d.start a = d.start b))
  have mem : b ∈ z := List.mem_filter.mpr ⟨hb, by simp⟩
  have pos : 0 < (z.map d.area).sum := by
    have hh := (List.perm_cons_erase mem).map d.area
    have eq := hh.sum_nat
    rw [List.map_cons, List.sum_cons] at eq
    have := d.area_pos (h.inside b hb).1
    omega
  by_cases ex : ∃ a ∈ bs, d.stop a = d.start b
  · exact ex
  have nil : bs.filter (fun a => decide (d.stop a = d.start b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    exact fun e => ex ⟨_,ha,e⟩
  rw [nil, List.map_nil, List.sum_nil] at bal
  exact False.elim ((Nat.ne_of_gt pos) bal.symm)

private theorem coordinate_dvd (h : Layout r bs) (d : Axis) (b : Box)
    (hb : b ∈ bs) : d.width r ∣ fact bs.length * (d.start b - d.start r) := by
  by_cases lo : d.start r < d.start b
  · obtain ⟨a,ha,eq⟩ := h.incoming d b hb lo
    have p := d.width_pos (h.inside a ha).1
    have lower := (d.bounds (h.inside _ ha)).1
    unfold stop at eq
    have decr : d.start a < d.start b := by omega
    have dif : d.start b - d.start r = d.start a - d.start r + d.width a := by omega
    rw [dif,Nat.mul_add]
    exact Nat.dvd_add (coordinate_dvd h d a ha) (h.factorial_grid d a ha).1
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt lo), Nat.mul_zero]
    exact Nat.dvd_zero _
termination_by d.start b

theorem start_exact (h : Layout r bs) (d : Axis) (b : Box) (hb : b ∈ bs) :
    fact bs.length * (d.start b - d.start r) = d.width r * d.left (fact bs.length) r b :=
  (Nat.mul_div_cancel' (h.coordinate_dvd d b hb)).symm

theorem end_exact (h : Layout r bs) (d : Axis) (b : Box) (hb : b ∈ bs) :
    let D := fact bs.length
    D * (d.stop b - d.start r) = d.width r * (d.left D r b + d.unitWidth D r b) := by
  have lo := (d.bounds (h.inside _ hb)).1
  have e : d.stop b - d.start r = (d.start b - d.start r) + d.width b := by
    unfold stop; omega
  dsimp only
  rw [e,Nat.mul_add,h.start_exact d b hb,h.width_exact d b hb,Nat.mul_add]

def shape (D : Nat) (r b : Box) : Shape :=
  (Axis.x.unitWidth D r b, Axis.y.unitWidth D r b, Axis.z.unitWidth D r b)

def spectra (r : Box) (bs : List Box) : Spectra :=
  let D := fact bs.length
  (bs.map (Axis.x.unitWidth D r), bs.map (Axis.y.unitWidth D r), bs.map (Axis.z.unitWidth D r))

def blockVolume (n : Nat) := fact n * fact n * fact n / n

theorem shape_matches (h : Layout r bs) (b : Box) (hb : b ∈ bs) :
    Matches r b (fact bs.length) (shape (fact bs.length) r b) :=
  ⟨h.width_exact .x b hb, h.width_exact .y b hb, h.width_exact .z b hb⟩

theorem shape_volume (h : Layout r bs) (b : Box) (hb : b ∈ bs) :
    product (shape (fact bs.length) r b) = blockVolume bs.length := by
  let D := fact bs.length
  let s := shape D r b
  have H : 0 < volume r :=
    Nat.mul_pos (Nat.mul_pos h.positive.1 h.positive.2.1) h.positive.2.2
  obtain ⟨hx,hy,hz⟩ := h.shape_matches b hb
  have u : volume r * product s = D * D * D * volume b := by
    change r.dx * r.dy * r.dz * (s.1 * s.2.1 * s.2.2) = D * D * D * (b.dx * b.dy * b.dz)
    calc
      _ = (r.dx * s.1) * (r.dy * s.2.1) * (r.dz * s.2.2) := by ac_rfl
      _ = (D * b.dx) * (D * b.dy) * (D * b.dz) := by
        dsimp only [s, D]
        rw [hx, hy, hz]
      _ = _ := by ac_rfl
  symm
  apply Nat.div_eq_of_eq_mul_right (List.length_pos_of_mem hb)
  apply Nat.mul_left_cancel H
  change volume r * (D * D * D) = volume r * (bs.length * product s)
  rw [Nat.mul_left_comm (volume r) bs.length, u, Nat.mul_left_comm bs.length,
      h.volume_identity b hb,Nat.mul_comm]

theorem shape_pairing (h : Layout r bs) :
    Pairing (blockVolume bs.length) (spectra r bs) (bs.map (shape (fact bs.length) r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn := h.nontrivial
    obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (by omega : 0 < bs.length)
    rw [← h.shape_volume b hb]
    have pos (d : Axis) : 0 < d.unitWidth (fact bs.length) r b := by
      have e := Nat.mul_pos (fact_pos bs.length) (d.width_pos (h.inside b hb).1)
      rw [h.width_exact d b hb] at e
      exact Nat.pos_of_mul_pos_left e
    exact Nat.mul_pos (Nat.mul_pos (pos .x) (pos .y)) (pos .z)
  · apply List.pairwise_map.mpr
    apply h.distinct.imp_of_mem
    intro a b ha hb _ne same
    apply _ne
    obtain ⟨x,y,z⟩ := h.shape_matches a ha
    rw [same] at x y z
    obtain ⟨u,v,w⟩ := h.shape_matches b hb
    exact ⟨Nat.mul_left_cancel (fact_pos _) (x.trans u.symm),
           Nat.mul_left_cancel (fact_pos _) (y.trans v.symm),
           Nat.mul_left_cancel (fact_pos _) (z.trans w.symm)⟩
  · intro t ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    exact h.shape_volume b hb
  all_goals rw [List.map_map]; exact List.Perm.refl _

theorem shape_compatible (h : Layout r bs) :
    (bs.map (shape (fact bs.length) r)).Pairwise (Compatible (fact bs.length)) := by
  apply List.pairwise_map.mpr
  exact h.apart.imp_of_mem fun ha hb _ =>
    compatible h ha hb (h.shape_matches _ ha) (h.shape_matches _ hb)

theorem spectrum_product (h : Layout r bs) :
    let s := spectra r bs
    s.1.prod * s.2.1.prod * s.2.2.prod = (blockVolume bs.length) ^ bs.length := by
  let D := fact bs.length
  suffices ∀ cs : List Box, cs ⊆ bs →
      (cs.map (Axis.x.unitWidth D r)).prod * (cs.map (Axis.y.unitWidth D r)).prod *
      (cs.map (Axis.z.unitWidth D r)).prod = (blockVolume bs.length) ^ cs.length from
    this bs (fun _ h => h)
  intro cs
  induction cs with
  | nil => simp
  | cons b cs ih =>
    intro sub
    have hv := h.shape_volume b (sub (by simp))
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [← ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)), ← hv]
    change _ = _ * (Axis.x.unitWidth D r b * Axis.y.unitWidth D r b * Axis.z.unitWidth D r b)
    ac_rfl

end Layout
end Mondrian
