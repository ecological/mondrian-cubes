import Mondrian.Reduction
import Mondrian.Balance

/-! No nontrivial rectangular layout has fewer than five pieces.

In a minimum layout remove the boxes spanning a chosen direction. If any
boxes remain, each slice meets at least two of them. A lone surviving
transverse rectangle would give a smaller rectangular layout. Count both
ends of each remaining interval. Four incidences are required at the two
boundary faces, and each internal level accounts for at least three more.
Four pieces therefore permit just one internal level, which would give a
complete cut unless a spanning piece was removed. -/
namespace Mondrian
namespace ShortAxis
open Axis

variable {r : Box} {bs : List Box}

def short (d : Axis) (r : Box) (bs : List Box) :=
  bs.filter fun b => decide (d.width b < d.width r)

theorem mem {d : Axis} {b : Box} :
    b ∈ short d r bs ↔ b ∈ bs ∧ d.width b < d.width r := by
  simp [short]

private theorem liftAt (h : Layout r bs) (d : Axis) (t i j : Nat)
    (ht : d.active t r) {b : Box} (hb : b ∈ short d r bs)
    (hi : d.next.active i b) (hj : d.prev.active j b) :
    ∃ c ∈ short d r bs, d.active t c ∧ d.next.active i c ∧ d.prev.active j c := by
  obtain ⟨hb,hp⟩ := mem.mp hb
  have hin := h.inside b hb
  have hosti := d.next.bounds hin
  have hostj := d.prev.bounds hin
  have hi' : d.next.active i r := by unfold active at *; omega
  have hj' : d.prev.active j r := by unfold active at *; omega
  have find : ∃ c ∈ bs, d.active t c ∧ d.next.active i c ∧ d.prev.active j c := by
    cases d
    · obtain ⟨c,hc,p⟩ := h.covers t i j ⟨ht.1,ht.2,hi'.1,hi'.2,hj'⟩
      exact ⟨c,hc,⟨p.1,p.2.1⟩,⟨p.2.2.1,p.2.2.2.1⟩,p.2.2.2.2⟩
    · obtain ⟨c,hc,p⟩ := h.covers j t i ⟨hj'.1,hj'.2,ht.1,ht.2,hi'⟩
      exact ⟨c,hc,⟨p.2.2.1,p.2.2.2.1⟩,p.2.2.2.2,⟨p.1,p.2.1⟩⟩
    · obtain ⟨c,hc,p⟩ := h.covers i j t ⟨hi'.1,hi'.2,hj'.1,hj'.2,ht⟩
      exact ⟨c,hc,p.2.2.2.2,⟨p.1,p.2.1⟩,⟨p.2.2.1,p.2.2.2.1⟩⟩
  obtain ⟨c,hc,pc,qi,qj⟩ := find
  refine ⟨c,mem.mpr ⟨hc,?_⟩,pc,qi,qj⟩
  by_cases e : c = b
  · exact e.symm ▸ hp
  have sep := (List.pairwise_cons.mp (h.apart.perm (List.perm_cons_erase hb)
      (by intro a c h; unfold Apart at *; omega))).1 c ((List.mem_erase_of_ne e).mpr hc)
  have cin := h.inside c hc
  unfold InHost Positive at hin cin
  unfold Apart at sep
  cases d <;> simp only [active,width,start,stop,next,prev] at hi hj qi qj ⊢ <;> omega

private def stretch (d : Axis) (r b : Box) : Box :=
  match d with
  | .x => {b with x := r.x, dx := r.dx}
  | .y => {b with y := r.y, dy := r.dy}
  | .z => {b with z := r.z, dz := r.dz}

private theorem two_if_one (h : Layout r bs) (d : Axis) (b : Box) (hb : b ∈ short d r bs) :
    2 ≤ (short d r bs).length := by
  have hi := h.inside b (mem.mp hb).1
  have a := d.bounds hi
  have u := (mem.mp hb).2
  have p := d.width_pos h.positive
  have vi := d.next.width_pos hi.1
  have vj := d.prev.width_pos hi.1
  have t : ∃ t, d.active t r ∧ ¬d.active t b := by
    unfold active
    unfold stop at *
    by_cases e : d.start b = d.start r
    · exact ⟨d.stop b, by unfold stop; omega, by unfold stop; omega⟩
    · exact ⟨d.start r, by omega, by omega⟩
  obtain ⟨t,ht,out⟩ := t
  obtain ⟨c,hc,inc,_⟩ := liftAt h d t (d.next.start b) (d.prev.start b) ht hb
    ⟨Nat.le_refl _,by unfold stop; omega⟩ ⟨Nat.le_refl _,by unfold stop; omega⟩
  have ne : c ≠ b := by intro e; subst c; contradiction
  have z := List.length_pos_of_mem ((List.mem_erase_of_ne ne).mpr hc)
  rw [List.length_erase_of_mem hb] at z
  omega

private theorem lone (h : Layout r bs) (d : Axis) (t : Nat) (ht : d.active t r)
    (a : Box) (ha : a ∈ short d r bs) (only : ∀ c ∈ short d r bs, d.active t c → c = a) :
    Layout (stretch d r a) (short d r bs) := by
  have ai := h.inside a (mem.mp ha).1
  have p := h.positive
  have covered (b : Box) (hb : b ∈ short d r bs) (i j : Nat)
      (hi : d.next.active i b) (hj : d.prev.active j b) :
      d.next.active i a ∧ d.prev.active j a := by
    obtain ⟨c,hc,pt,q⟩ := liftAt h d t i j ht hb hi hj
    exact only c hc pt ▸ q
  refine h.restrict List.filter_sublist ?_ (two_if_one h d a ha) ?_ ?_
  · cases d <;> simp only [stretch,Positive,InHost] at ai p ⊢ <;> omega
  · intro b hb
    have bi := h.inside b (mem.mp hb).1
    have vi := d.next.width_pos bi.1
    have vj := d.prev.width_pos bi.1
    have l := covered b hb (d.next.start b) (d.prev.start b)
      ⟨Nat.le_refl _,by unfold stop; omega⟩ ⟨Nat.le_refl _,by unfold stop; omega⟩
    have u := covered b hb (d.next.stop b - 1) (d.prev.stop b - 1)
      (by unfold active stop; omega) (by unfold active stop; omega)
    cases d <;> simp only [stretch,InHost,active,start,stop,width,next,prev] at l u bi ⊢ <;> exact ⟨bi.1,by omega⟩
  · intro i j k hit
    cases d
    · obtain ⟨c,hc,pc,qi,qj⟩ := liftAt h .x i j k ⟨hit.1,hit.2.1⟩ ha
        ⟨hit.2.2.1,hit.2.2.2.1⟩ hit.2.2.2.2
      exact ⟨c,hc,pc.1,pc.2,qi.1,qi.2,qj⟩
    · obtain ⟨c,hc,pc,qi,qj⟩ := liftAt h .y j k i ⟨hit.2.2.1,hit.2.2.2.1⟩ ha
        hit.2.2.2.2 ⟨hit.1,hit.2.1⟩
      exact ⟨c,hc,qj.1,qj.2,pc.1,pc.2,qi⟩
    · obtain ⟨c,hc,pc,qi,qj⟩ := liftAt h .z k i j hit.2.2.2.2 ha
        ⟨hit.1,hit.2.1⟩ ⟨hit.2.2.1,hit.2.2.2.1⟩
      exact ⟨c,hc,qi.1,qi.2,qj.1,qj.2,pc⟩

def Minimal (bs : List Box) : Prop :=
  ∀ s xs, Layout s xs → bs.length ≤ xs.length

private theorem size_two (h : Layout r bs) (nc : Uncut r bs) (minimal : Minimal bs)
    (d : Axis) (hs : 0 < (short d r bs).length) (t : Nat) (ht : d.active t r) :
    2 ≤ ((short d r bs).filter (fun b => decide (d.active t b))).length := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos hs
  have bi := h.inside b (mem.mp hb).1
  have vi := d.next.width_pos bi.1
  have vj := d.prev.width_pos bi.1
  obtain ⟨a,ha,pa,_⟩ := liftAt h d t (d.next.start b) (d.prev.start b) ht hb
    ⟨Nat.le_refl _,by unfold stop; omega⟩ ⟨Nat.le_refl _,by unfold stop; omega⟩
  by_cases H : 2 ≤ ((short d r bs).filter fun b => decide (d.active t b)).length
  · exact H
  exfalso
  have ma : a ∈ (short d r bs).filter (fun b => decide (d.active t b)) :=
    List.mem_filter.mpr ⟨ha,decide_eq_true pa⟩
  have one := List.length_pos_of_mem ma
  obtain ⟨c,e⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm (by omega) one)
  have only : ∀ u ∈ short d r bs, d.active t u → u = a := by
    intro u hu active
    have mu : u ∈ (short d r bs).filter (fun b => decide (d.active t b)) :=
      List.mem_filter.mpr ⟨hu,decide_eq_true active⟩
    rw [e,List.mem_singleton] at ma mu
    exact mu.trans ma.symm
  have small := lone h d t ht a ha only
  have eq : short d r bs = bs := List.Sublist.eq_of_length_le List.filter_sublist (minimal _ _ small)
  rw [eq] at small
  have pos := h.positive
  unfold Positive at pos
  obtain ⟨lo,hlo,plo⟩ := h.covers r.x r.y r.z (by unfold Contains; omega)
  obtain ⟨hi,hhi,phi⟩ := h.covers (r.x + r.dx - 1) (r.y + r.dy - 1) (r.z + r.dz - 1)
    (by unfold Contains; omega)
  have l := small.inside lo hlo
  have u := small.inside hi hhi
  have ns := no_double_span_in_host h nc a (mem.mp ha).1
  unfold Contains at plo phi
  cases d <;> simp only [InHost,stretch] at l u <;> omega

private theorem short_ends (h : Layout r bs) (nc : Uncut r bs) (minimal : Minimal bs)
    (d : Axis) (hs : 0 < (short d r bs).length) :
    2 ≤ ((short d r bs).filter fun b => decide (d.start b = d.start r)).length ∧
    2 ≤ ((short d r bs).filter fun b => decide (d.stop b = d.stop r)).length := by
  have p := d.width_pos h.positive
  have l := size_two h nc minimal d hs (d.start r) (by unfold active stop; omega)
  have u := size_two h nc minimal d hs (d.stop r - 1) (by unfold active stop; omega)
  have ll : (short d r bs).filter (fun b => decide (d.active (d.start r) b)) =
      (short d r bs).filter (fun b => decide (d.start b = d.start r)) := by
    apply List.filter_congr
    intro b hb
    have ib := h.inside b (mem.mp hb).1
    have pb := d.width_pos ib.1
    have bb := d.bounds ib
    apply decide_eq_decide.mpr
    unfold active stop
    omega
  have uu : (short d r bs).filter (fun b => decide (d.active (d.stop r - 1) b)) =
      (short d r bs).filter (fun b => decide (d.stop b = d.stop r)) := by
    apply List.filter_congr
    intro b hb
    have ib := h.inside b (mem.mp hb).1
    have pb := d.width_pos ib.1
    have bb := d.bounds ib
    apply decide_eq_decide.mpr
    unfold active
    unfold stop at *
    omega
  exact ⟨ll ▸ l,uu ▸ u⟩

def node (d : Axis) (t : Nat) (b : Box) : Bool :=
  decide (d.start b = t ∨ d.stop b = t)

private theorem count_three {d : Axis} {t : Nat}
    (h : Layout r bs) (lt : d.start r < t) (ut : t < d.stop r)
    (present : ∃ b ∈ short d r bs, node d t b = true) :
    3 ≤ ((short d r bs).filter (node d t)).length := by
  let ends := bs.filter (fun b => decide (d.stop b = t))
  let starts := bs.filter (fun b => decide (d.start b = t))
  have em (a : Box) : a ∈ ends ↔ a ∈ bs ∧ d.stop a = t := by simp [ends]
  have sm (a : Box) : a ∈ starts ↔ a ∈ bs ∧ d.start a = t := by simp [starts]
  have bal : (ends.map d.area).sum = (starts.map d.area).sum := h.balance d t lt ut
  have perm : (ends ++ starts).Perm ((short d r bs).filter (node d t)) := by
    have P := List.filter_append_perm (fun b => decide (d.stop b = t))
      ((short d r bs).filter (node d t))
    rw [List.filter_filter, List.filter_filter, short, List.filter_filter, List.filter_filter] at P
    have aux (b : Box) (hb : b ∈ bs) := d.bounds (h.inside b hb)
    refine Eq.mp (congrArg (fun (ys : List Box) => ys.Perm ((short d r bs).filter (node d t))) ?_) P
    congr 1
    · apply List.filter_congr
      intro b hb
      have v := aux b hb
      have z := d.width_pos (h.inside b hb).1
      apply Bool.eq_iff_iff.mpr
      simp only [node, Bool.and_eq_true, decide_eq_true_eq]
      unfold stop at *
      omega
    · apply List.filter_congr
      intro b hb
      have v := aux b hb
      have z := d.width_pos (h.inside b hb).1
      apply Bool.eq_iff_iff.mpr
      simp only [node, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      unfold stop at *
      omega
  rw [← perm.length_eq, List.length_append]
  obtain ⟨b,hb,hit⟩ := present
  have hit' : b ∈ ends ++ starts := perm.mem_iff.mpr (List.mem_filter.mpr ⟨hb,hit⟩)
  have p : 0 < ends.length + starts.length := by
    rw [← List.length_append]
    exact List.length_pos_of_mem hit'
  have pos (xs : List Box) (sub : xs ⊆ bs) : (xs.map d.area).sum = 0 ↔ xs.length = 0 := by
    cases xs with
    | nil => simp
    | cons a xs =>
      have z := d.area_pos (h.inside a (sub (by simp))).1
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have E := pos ends (fun _ h => ((em _).mp h).1)
  have S := pos starts (fun _ h => ((sm _).mp h).1)
  by_cases big : 3 ≤ ends.length + starts.length
  · exact big
  exfalso
  obtain ⟨a,ea⟩ := List.length_eq_one_iff.mp (show ends.length = 1 by omega)
  obtain ⟨b,eb⟩ := List.length_eq_one_iff.mp (show starts.length = 1 by omega)
  obtain ⟨ha,sa⟩ := (em a).mp (by simp [ea])
  obtain ⟨hb,sb⟩ := (sm b).mp (by simp [eb])
  apply h.no_single_transition d t a b ha hb sa sb
  · intro c hc e
    have := (em c).mpr ⟨hc,e⟩
    simpa [ea] using this
  · intro c hc e
    have := (sm c).mpr ⟨hc,e⟩
    simpa [eb] using this

/-- A short interval has only two endpoints, counted here against two
boundary planes and two distinct interior levels. -/
private theorem budget (d : Axis) (l u t v : Nat) (lt : l < t) (tu : t < u)
    (lv : l < v) (vu : v < u) (ne : t ≠ v) (xs : List Box) :
    (xs.filter fun b => decide (d.start b = l)).length +
    (xs.filter fun b => decide (d.stop b = u)).length +
    (xs.filter (node d t)).length + (xs.filter (node d v)).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.filter_cons,node, List.length_cons,decide_eq_true_eq] at *
    split <;> split <;> split <;> split <;> try simp only [List.length_cons]
    all_goals omega

def Internal (d : Axis) (r : Box) (bs : List Box) (t : Nat) :=
  d.start r < t ∧ t < d.stop r ∧ ∃ b ∈ short d r bs, node d t b = true

theorem interior_or (h : Layout r bs) (d : Axis) {b : Box}
    (hb : b ∈ short d r bs) : Internal d r bs (d.start b) ∨ Internal d r bs (d.stop b) := by
  have ib := h.inside b (mem.mp hb).1
  have pb := d.width_pos ib.1
  have bb := d.bounds ib
  have w := (mem.mp hb).2
  unfold stop at bb
  by_cases e : d.start r < d.start b
  · exact .inl ⟨e,by unfold stop;omega,b,hb,by simp [node]⟩
  · exact .inr ⟨by unfold stop;omega,by unfold stop;omega,b,hb,by simp [node]⟩

theorem unique_level (h : Layout r bs) (nc : Uncut r bs) (minimal : Minimal bs)
    (d : Axis) (k : (short d r bs).length ≤ 4)
    {t v : Nat} (a : Internal d r bs t) (b : Internal d r bs v) : t = v := by
  by_cases e : t = v
  · exact e
  have n := budget d _ _ _ _ a.1 a.2.1 b.1 b.2.1 e (short d r bs)
  have m := count_three h a.1 a.2.1 a.2.2
  have p := count_three h b.1 b.2.1 b.2.2
  obtain ⟨c,hc,_⟩ := a.2.2
  have z := short_ends h nc minimal d (List.length_pos_of_mem hc)
  omega

theorem same_level (h : Layout r bs) (nc : Uncut r bs) (minimal : Minimal bs)
    (d : Axis) (k : (short d r bs).length ≤ 4)
    {t : Nat} (a : Internal d r bs t) {b : Box} (hb : b ∈ short d r bs) :
    (d.start b = d.start r ∧ d.stop b = t) ∨ (d.start b = t ∧ d.stop b = d.stop r) := by
  have ib := h.inside b (mem.mp hb).1
  have pb := d.width_pos ib.1
  have bb := d.bounds ib
  have f : d.start b < d.stop b := by unfold stop; omega
  have el : d.start r < d.start b → t = d.start b := fun lt =>
    unique_level h nc minimal d k a ⟨lt,by omega,b,hb,by simp [node]⟩
  have eu : d.stop b < d.stop r → t = d.stop b := fun lt =>
    unique_level h nc minimal d k a ⟨by omega,lt,b,hb,by simp [node]⟩
  have w := (mem.mp hb).2
  unfold stop at *
  omega

private theorem full_witness (h : Layout r bs) (nc : Uncut r bs) (minimal : Minimal bs)
    (d : Axis) (k : (short d r bs).length ≤ 4) :
    ∃ b ∈ bs, d.width b = d.width r := by
  have aux (b : Box) (hb : b ∈ bs) : d.width b ≤ d.width r := by
    have := d.bounds (h.inside b hb)
    unfold stop at this
    omega
  by_cases p : 0 < (short d r bs).length
  · obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos p
    have ti : ∃ t, Internal d r bs t := by
      rcases interior_or h d hc with e | e <;> exact ⟨_, e⟩
    obtain ⟨t,ht⟩ := ti
    have cross : ∃ b ∈ bs, d.start b < t ∧ t < d.stop b := by
      cases d
      · exact nc.1 t ht.1 ht.2.1
      · exact nc.2.1 t ht.1 ht.2.1
      · exact nc.2.2 t ht.1 ht.2.1
    obtain ⟨b,hb,u,v⟩ := cross
    refine ⟨b,hb,Nat.le_antisymm (aux b hb) (Nat.le_of_not_gt ?_)⟩
    intro w
    have := same_level h nc minimal d k ht (mem.mpr ⟨hb,w⟩)
    omega
  · obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.nontrivial)
    refine ⟨b,hb,Nat.le_antisymm (aux b hb) (Nat.le_of_not_gt ?_)⟩
    exact fun w => p (List.length_pos_of_mem (mem.mpr ⟨hb,w⟩))

theorem single_count (h : Layout r bs) (nc : Uncut r bs) (minimal : Minimal bs)
    (d : Axis) (k : (short d r bs).length ≤ 4) (hs : 0 < (short d r bs).length) :
    (short d r bs).length = 4 := by
  obtain ⟨lo,hi⟩ := short_ends h nc minimal d hs
  have p := (List.filter_append_perm (fun b => decide (d.start b = d.start r)) (short d r bs)).length_eq
  rw [List.length_append] at p
  obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos hs
  have ti : ∃ t, Internal d r bs t := by
    rcases interior_or h d hc with e | e <;> exact ⟨_, e⟩
  obtain ⟨t,ht⟩ := ti
  have eq : ((short d r bs).filter fun b => !decide (d.start b = d.start r)) =
      ((short d r bs).filter fun b => decide (d.stop b = d.stop r)) := by
    apply List.filter_congr
    intro b hb
    have bds := same_level h nc minimal d k ht hb
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    have := ht.1
    have := ht.2.1
    omega
  rw [eq] at p
  omega

theorem all_or_four (h : Layout r bs) (nc : Uncut r bs) (minimal : Minimal bs)
    (d : Axis) (k : (short d r bs).length ≤ 4) :
    (∀ b ∈ bs, d.width b = d.width r) ∨
    ((short d r bs).length = 4 ∧ 5 ≤ bs.length) := by
  by_cases hs : 0 < (short d r bs).length
  · obtain ⟨b,hb,e⟩ := full_witness h nc minimal d k
    have len := single_count h nc minimal d k hs
    have lt : (short d r bs).length < bs.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨b,hb,by simp [e]⟩
    exact .inr ⟨len, by omega⟩
  · left
    intro b hb
    have := d.bounds (h.inside b hb)
    unfold stop at this
    exact Nat.le_antisymm (by omega) (Nat.le_of_not_gt
      (fun w => hs (List.length_pos_of_mem (mem.mpr ⟨hb,w⟩))))

end ShortAxis

theorem five_le_of_uncut {r : Box} {bs : List Box} (h : Layout r bs)
    (nc : Uncut r bs) : 5 ≤ bs.length := by
  by_cases g : 5 ≤ bs.length
  · exact g
  have minimal : ShortAxis.Minimal bs := by
    intro s xs p
    obtain ⟨_,_,_,sub,_,lo⟩ := p.uncut_sublayout
    have := sub.length_le
    omega
  obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.nontrivial)
  have eq (d : Axis) : d.width b = d.width r := by
    have k : (ShortAxis.short d r bs).length ≤ 4 := Nat.le_trans (List.length_filter_le _ _) (by omega)
    exact ((ShortAxis.all_or_four h nc minimal d k).resolve_right (fun p => g p.2)) b hb
  have ex : b.dx = r.dx := eq .x
  have ey : b.dy = r.dy := eq .y
  have := (no_double_span_in_host h nc b hb).1
  omega

theorem Layout.five_le {r : Box} {bs : List Box} (h : Layout r bs) : 5 ≤ bs.length := by
  obtain ⟨_,_,p,sub,nc,_⟩ := h.uncut_sublayout
  exact Nat.le_trans (five_le_of_uncut p nc) sub.length_le

end Mondrian
