import Mondrian.GraphBase
import Mondrian.Normalize

/-! Check a single projection using proposed vertex coordinates in integer
units of 10⁻¹⁵. The coordinates may be supplied by any algorithm. -/
namespace Mondrian.Graph

def scale : Nat := 10^15

def estimate (u : Nat → Nat) (e : Edge) := u e.2 - u e.1

def rounded (D z : Nat) := (D * z + scale / 2) / scale

def imbalance (m : Nat) (es : List Edge) (u : Nat → Nat) : Nat :=
  let ws := es.map fun e => (e, scale * scale / estimate u e)
  ((internal m).map fun t => Proposal.gap
    (ws.map (fun ew => if ew.1.2 = t then ew.2 else 0)).sum
    (ws.map (fun ew => if ew.1.1 = t then ew.2 else 0)).sum).sum

def admissible (n D R : Nat) (u : Nat → Nat) (e : Edge) : Bool :=
  let z := estimate u e
  let w := rounded D z
  decide (D / n < w ∧ w ≤ D ∧ D * D % w = 0 ∧ Proposal.gap (scale * w) (D * z) ≤ R)

def orderedGrid (D m : Nat) (u : Nat → Nat) : Bool :=
  (List.range (m+1)).all fun i => decide (rounded D (u i) < rounded D (u (i+1)))

def certify (n m : Nat) (es : List Edge) (u : Nat → Nat) (accept : List Nat → Bool) : Bool :=
  let D := Grid.fact n
  let R := (imbalance m es u + n) * D
  decide (u 0 = 0 ∧ u (m+1) = scale) &&
  es.all (fun e => decide (0 < estimate u e ∧ estimate u e ≤ scale)) &&
  decide (2 * R < scale) &&
  (!(es.all (admissible n D R u)) ||
   (decide (2 * (m * R) < scale) && !(orderedGrid D m u)) ||
   accept (es.map (fun e => rounded D (estimate u e))))

variable {r : Box} {bs : List Box} {d : Axis} {m R : Nat}
  {rank coord u : Nat → Nat} {es : List Edge} {accept : List Nat → Bool}

private theorem internal_le {t : Nat} (ht : t ∈ internal m) : t ≤ m+1 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  have := List.mem_range.mp hj
  omega

private theorem imbalance_eq (enc : Encoding r bs d m rank coord)
    (pm : (edges d bs rank).Perm es) (u : Nat → Nat) :
    imbalance m es u =
      Proposal.residual bs d scale (u ∘ rank) ((internal m).map coord) := by
  simp only [imbalance, Proposal.residual, Proposal.mass,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have inv := enc.inverse t (internal_le ht)
  have term (f : Edge → Nat) (g : Box → Nat)
      (fg : ∀ b, f (edge d rank b) = rank (g b))
      (coordg : ∀ b ∈ bs, coord (rank (g b)) = g b) :
      (es.map (fun e => if f e = t then scale * scale / estimate u e else 0)).sum =
      (bs.map (fun b => if g b = coord t then Proposal.weight d scale (u ∘ rank) b else 0)).sum := by
    rw [← (pm.map _).sum_nat, edges, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have eq : rank (g b) = t ↔ g b = coord t :=
      ⟨fun he => by rw [← he,coordg b hb], fun he => by rw [he,inv]⟩
    simp only [Function.comp_apply,fg,eq]
    rfl
  simp only [Function.comp_apply]
  apply congr
  · exact congrArg Proposal.gap (term Prod.snd d.stop (fun _ => rfl) enc.stop)
  · exact term Prod.fst d.start (fun _ => rfl) enc.start

private def Correct (r : Box) (bs : List Box) (d : Axis) (rank u : Nat → Nat) (R : Nat) :=
  let D := Grid.fact bs.length
  ∀ b ∈ bs, Proposal.gap (scale * d.unitWidth D r b) (D * estimate u (edge d rank b)) ≤ R

private theorem correct_of_check (h : Layout r bs)
    (enc : Encoding r bs d m rank coord) (pm : (edges d bs rank).Perm es)
    (lo : u 0 = 0) (hi : u (m+1) = scale)
    (good : ∀ e ∈ es, 0 < estimate u e ∧ estimate u e ≤ scale) :
    Correct r bs d rank u ((imbalance m es u + bs.length) * Grid.fact bs.length) := by
  rw [imbalance_eq enc pm]
  have sl : (u ∘ rank) (d.start r) = 0 := by rw [Function.comp_apply,enc.left,lo]
  have sr : (u ∘ rank) (d.stop r) = scale := by rw [Function.comp_apply,enc.right,hi]
  have hw : ∀ b ∈ bs, 0 < Proposal.len d (u ∘ rank) b ∧ Proposal.len d (u ∘ rank) b ≤ scale :=
    fun b hb => good (edge d rank b) (pm.mem_iff.mp (List.mem_map.mpr ⟨b,hb,rfl⟩))
  exact fun b hb => Proposal.grid_certified h d scale (u ∘ rank) _ enc.levels sl sr hw b hb
    (h.width_exact d b hb)

private theorem all_admissible (h : Layout r bs) (nc : Uncut r bs)
    (pm : (edges d bs rank).Perm es) (bounds : Correct r bs d rank u R)
    (narrow : 2 * R < scale) :
    es.all (admissible bs.length (Grid.fact bs.length) R u) = true := by
  rw [List.all_eq_true]
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr he)
  have z := bounds b hb
  have w := h.admissible_width nc d b hb
  unfold admissible
  dsimp only
  have speed : rounded (Grid.fact bs.length) (estimate u (edge d rank b)) = d.unitWidth (Grid.fact bs.length) r b := Proposal.round_grid narrow z
  rw [speed]
  exact decide_eq_true ⟨w.2.1,w.2.2,Nat.mod_eq_zero_of_dvd w.1,z⟩

private theorem map_perm (pm : (edges d bs rank).Perm es) (f : Box → Nat) (g : Edge → Nat)
    (equal : ∀ b ∈ bs, g (edge d rank b) = f b) : (bs.map f).Perm (es.map g) := by
  have eq : bs.map f = (edges d bs rank).map g := by
    rw [edges,List.map_map]
    exact List.map_congr_left (fun b hb => (equal b hb).symm)
  rw [eq]
  exact pm.map g

private theorem perm_rounded (pm : (edges d bs rank).Perm es)
    (bounds : Correct r bs d rank u R) (narrow : 2 * R < scale) :
    (bs.map (d.unitWidth (Grid.fact bs.length) r)).Perm
      (es.map (fun e => rounded (Grid.fact bs.length) (estimate u e))) := by
  apply map_perm pm
  intro b hb
  have z := bounds b hb
  exact Proposal.round_grid narrow z

private theorem add_bound {j i k w l z D : Nat}
    (lt : j < i) (pl : l < z)
    (hp : Proposal.gap (scale * k) (D * l) ≤ j * R)
    (hw : Proposal.gap (scale * w) (D * (z - l)) ≤ R) :
    Proposal.gap (scale * (k+w)) (D * z) ≤ i * R := by
  have le := Nat.mul_le_mul_right R lt
  rw [Nat.succ_mul] at le
  have mono := Nat.mul_le_mul_left D (Nat.le_of_lt pl)
  rw [Nat.mul_sub] at hw
  rw [Nat.mul_add]
  unfold Proposal.gap at *
  omega

/-- A path from 0 to rank i costs at most i individual width errors. -/
private theorem coordinate_bound (h : Layout r bs) (enc : Encoding r bs d m rank coord)
    (v : Valid m (edges d bs rank)) (bounds : Correct r bs d rank u R)
    (lo : u 0 = 0)
    (positive : ∀ e ∈ edges d bs rank, 0 < estimate u e)
    (i : Nat) (hi : i ≤ m) :
    let D := Grid.fact bs.length
    ∃ k, D * (coord i - d.start r) = d.width r * k ∧
        Proposal.gap (scale * k) (D * u i) ≤ i * R := by
  let D := Grid.fact bs.length
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases zero : i = 0
    · subst i
      exact ⟨0,by simp [enc.beginCoord],by simp [Proposal.gap,lo]⟩
    obtain ⟨e,he,t⟩ := List.countP_pos_iff.mp (v.interior i (by omega) hi).1
    have lt := (v.ordered e he).1
    have upos := positive e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    change decide (rank (d.stop b) = i) = true at t
    have ti := of_decide_eq_true t
    change rank (d.start b) < rank (d.stop b) at lt
    rw [ti] at lt
    obtain ⟨k,eq,err⟩ := ih (rank (d.start b)) lt (by omega)
    rw [enc.start b hb] at eq
    have ek : k = d.left D r b :=
      Nat.mul_left_cancel (d.width_pos h.positive) (eq.symm.trans (h.start_exact d b hb))
    subst k
    refine ⟨d.left D r b + d.unitWidth D r b,?_,?_⟩
    · rw [← ti,enc.stop b hb]
      exact h.end_exact d b hb
    · have good := bounds b hb
      simp only [estimate,edge,ti] at upos good
      exact add_bound lt (Nat.lt_of_sub_pos upos) err good

private theorem final_round (D : Nat) : rounded D scale = D := by
  have z : Proposal.gap (scale * D) (D * scale) ≤ 0 := by
    rw [Nat.mul_comm D scale]
    simp [Proposal.gap]
  exact Proposal.round_grid (by decide : 2 * 0 < scale) z

private theorem grid_order (h : Layout r bs) (enc : Encoding r bs d m rank coord)
    (v : Valid m (edges d bs rank)) (bounds : Correct r bs d rank u R)
    (lo : u 0 = 0) (hi : u (m+1) = scale)
    (positive : ∀ e ∈ edges d bs rank, 0 < estimate u e)
    (tight : 2 * (m * R) < scale) : orderedGrid (Grid.fact bs.length) m u = true := by
  let D := Grid.fact bs.length
  have exact_coord (i : Nat) (ile : i ≤ m+1) :
      D * (coord i - d.start r) = d.width r * rounded D (u i) := by
    by_cases last : i = m+1
    · subst i
      rw [hi,final_round,enc.endCoord,Axis.stop,Nat.add_sub_cancel_left,Nat.mul_comm]
    obtain ⟨k,ek,hk⟩ := coordinate_bound h enc v bounds lo positive i (by omega)
    have small : 2 * (i * R) < scale :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right R (by omega : i ≤ m))) tight
    have rk : rounded D (u i) = k := Proposal.round_grid small hk
    rw [rk]
    exact ek
  rw [orderedGrid,List.all_eq_true]
  intro i hi'
  have ile := List.mem_range.mp hi'
  have ge : d.start r ≤ coord i := by
    rw [← enc.beginCoord]
    by_cases zero : i = 0
    · rw [zero]; exact Nat.le_refl _
    exact Nat.le_of_lt (enc.strict _ _ (by omega) (by omega))
  have lt := enc.strict i (i+1) (by omega) (by omega)
  have growth := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt_sub_right ge lt) (Grid.fact_pos bs.length)
  change D * (coord i - d.start r) < D * (coord (i+1) - d.start r) at growth
  rw [exact_coord i (by omega),exact_coord (i+1) (by omega)] at growth
  exact decide_eq_true (Nat.lt_of_mul_lt_mul_left growth)

/-- For a realizable projection, a successful check forces acceptance of
the exact normalized widths. A failed check has no mathematical meaning. -/
theorem certify_sound (h : Layout r bs) (nc : Uncut r bs) (d : Axis)
    (enc : Encoding r bs d m rank coord) (v : Valid m (edges d bs rank))
    (pm : (edges d bs rank).Perm es) (pass : certify bs.length m es u accept = true) :
    ∃ ws, accept ws = true ∧ (bs.map (d.unitWidth (Grid.fact bs.length) r)).Perm ws := by
  simp only [certify, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨⟨lo,hi⟩,good⟩,narrow⟩,result⟩ := pass
  have bounds := correct_of_check h enc pm lo hi good
  rcases result with (bad | ⟨tight,bad⟩) | ok
  · have ok := all_admissible h nc pm bounds narrow
    rw [ok] at bad
    contradiction
  · have pos : ∀ e ∈ edges d bs rank, 0 < estimate u e :=
      fun e he => (good e (pm.mem_iff.mp he)).1
    have ok := grid_order h enc v bounds lo hi pos tight
    rw [ok] at bad
    contradiction
  · exact ⟨_,ok,perm_rounded pm bounds narrow⟩

end Mondrian.Graph
