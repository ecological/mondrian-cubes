import Mondrian.Filter
import Mondrian.Four

/-! Across an interior level, a single transverse face cannot be replaced
by two, three or four boxes with a common opposite endpoint. Their union
would itself be a smaller rectangular layout. -/
namespace Mondrian
namespace Transition
open Axis

variable {r : Box} {bs : List Box}

/-- Trace a cell across two slices. When the original box has left the
slice, the new box could not have been active in the original slice. -/
private theorem exchange (h : Layout r bs) (d : Axis) {t u : Nat}
    (hu : d.active u r) {b : Box} (hb : b ∈ bs) (bt : d.active t b)
    (bu : ¬ d.active u b) (i j : Nat) (hi : d.next.active i b) (hj : d.prev.active j b) :
    ∃ c ∈ bs, d.active u c ∧ ¬ d.active t c ∧ d.next.active i c ∧ d.prev.active j c := by
  have ib := h.inside b hb
  have ri := d.next.bounds ib
  have rj := d.prev.bounds ib
  have hi' : d.next.active i r := by unfold active at *; omega
  have hj' : d.prev.active j r := by unfold active at *; omega
  have find : ∃ c ∈ bs, d.active u c ∧ d.next.active i c ∧ d.prev.active j c := by
    cases d
    · obtain ⟨c,hc,p⟩ := h.covers u i j ⟨hu.1,hu.2,hi'.1,hi'.2,hj'⟩
      exact ⟨c,hc,⟨p.1,p.2.1⟩,⟨p.2.2.1,p.2.2.2.1⟩,p.2.2.2.2⟩
    · obtain ⟨c,hc,p⟩ := h.covers j u i ⟨hj'.1,hj'.2,hu.1,hu.2,hi'⟩
      exact ⟨c,hc,⟨p.2.2.1,p.2.2.2.1⟩,p.2.2.2.2,⟨p.1,p.2.1⟩⟩
    · obtain ⟨c,hc,p⟩ := h.covers i j u ⟨hi'.1,hi'.2,hj'.1,hj'.2,hu⟩
      exact ⟨c,hc,p.2.2.2.2,⟨p.1,p.2.1⟩,⟨p.2.2.1,p.2.2.2.1⟩⟩
  obtain ⟨c,hc,pc,qi,qj⟩ := find
  refine ⟨c,hc,pc,?_,qi,qj⟩
  intro ct
  have ne : c ≠ b := by rintro rfl; contradiction
  have sep := (List.pairwise_cons.mp (h.apart.perm (List.perm_cons_erase hb)
      (by intro a c h; unfold Apart at *; omega))).1 c ((List.mem_erase_of_ne ne).mpr hc)
  unfold Apart at sep
  cases d <;> simp only [active,width,start,stop,next,prev] at hi hj qi qj bt ct <;> omega

private def prism (d : Axis) (a b : Box) : Box :=
  match d with
  | .x => {a with x := b.x, dx := b.dx}
  | .y => {a with y := b.y, dy := b.dy}
  | .z => {a with z := b.z, dz := b.dz}

private theorem assembled (h : Layout r bs) (d : Axis) {t u : Nat}
    (ht : d.active t r) (hu : d.active u r) {one many : List Box}
    (single : ∀ b, b ∈ one ↔ b ∈ bs ∧ d.active t b ∧ ¬ d.active u b)
    (group : ∀ b, b ∈ many ↔ b ∈ bs ∧ d.active u b ∧ ¬ d.active t b)
    (sub : many.Sublist bs) (k : one.length = 1) (l : 2 ≤ many.length)
    (common : ∀ b ∈ many, ∀ c ∈ many, d.start b = d.start c ∧ d.stop b = d.stop c) :
    5 ≤ many.length := by
  obtain ⟨a,e⟩ := List.length_eq_one_iff.mp k
  obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (show 0 < many.length by omega)
  obtain ⟨ha,ta,ua⟩ := (single a).mp (by simp [e])
  have ai := h.inside a ha
  have bi := h.inside b (sub.subset hb)
  have covered (c : Box) (hc : c ∈ many) (i j : Nat)
      (hi : d.next.active i c) (hj : d.prev.active j c) :
      d.next.active i a ∧ d.prev.active j a := by
    obtain ⟨m,uc,tc⟩ := (group c).mp hc
    obtain ⟨z,hz,tz,uz,q⟩ := exchange h d ht m uc tc i j hi hj
    have eq := (single z).mpr ⟨hz,tz,uz⟩
    rw [e] at eq
    exact List.eq_of_mem_singleton eq ▸ q
  have fill (v i j : Nat) (hv : d.active v b) (hi : d.next.active i a)
      (hj : d.prev.active j a) :
      ∃ c ∈ many, d.active v c ∧ d.next.active i c ∧ d.prev.active j c := by
    obtain ⟨c,hc,uc,tc,q⟩ := exchange h d hu ha ta ua i j hi hj
    have m := (group c).mpr ⟨hc,uc,tc⟩
    have := common c m b hb
    exact ⟨c,m,by unfold active at hv ⊢; omega,q⟩
  apply Layout.five_le (r := prism d a b)
  refine h.restrict sub ?_ l ?_ ?_
  · cases d <;> simp only [prism,Positive,InHost] at ai bi ⊢ <;> omega
  · intro c hc
    have ci := h.inside c (sub.subset hc)
    have vi := d.next.width_pos ci.1
    have vj := d.prev.width_pos ci.1
    have co := common c hc b hb
    have lo := covered c hc (d.next.start c) (d.prev.start c)
      (by unfold active stop; omega) (by unfold active stop; omega)
    have up := covered c hc (d.next.stop c - 1) (d.prev.stop c - 1)
      (by unfold active stop; omega) (by unfold active stop; omega)
    cases d <;> simp only [prism,InHost,active,start,stop,width,next,prev] at lo up co ⊢ <;>
      exact ⟨ci.1,by omega⟩
  · intro i j k hit
    cases d
    · obtain ⟨c,hc,pc,qi,qj⟩ := fill i j k ⟨hit.1,hit.2.1⟩
        ⟨hit.2.2.1,hit.2.2.2.1⟩ hit.2.2.2.2
      exact ⟨c,hc,pc.1,pc.2,qi.1,qi.2,qj⟩
    · obtain ⟨c,hc,pc,qi,qj⟩ := fill j k i ⟨hit.2.2.1,hit.2.2.2.1⟩
        hit.2.2.2.2 ⟨hit.1,hit.2.1⟩
      exact ⟨c,hc,qj.1,qj.2,pc.1,pc.2,qi⟩
    · obtain ⟨c,hc,pc,qi,qj⟩ := fill k i j hit.2.2.2.2
        ⟨hit.1,hit.2.1⟩ ⟨hit.2.2.1,hit.2.2.2.1⟩
      exact ⟨c,hc,qi.1,qi.2,qj.1,qj.2,pc⟩

open Graph

private theorem same {xs : List Box} {f : Box → Nat} (u : uniform (xs.map f) = true)
    {a b : Box} (ha : a ∈ xs) (hb : b ∈ xs) : f a = f b := by
  have p := List.all_eq_true.mp u
  exact (beq_iff_eq.mp (p _ (List.mem_map_of_mem ha))).trans
    (beq_iff_eq.mp (p _ (List.mem_map_of_mem hb))).symm

theorem clean (h : Layout r bs) (d : Axis) {m : Nat} {rank coord : Nat → Nat}
    (enc : Encoding r bs d m rank coord) (v : Valid m (edges d bs rank)) :
    Clean m (edges d bs rank) := by
  intro t lt ut
  let ends := bs.filter (fun b => rank (d.stop b) == t)
  let born := bs.filter (fun b => rank (d.start b) == t)
  have ee : endsAt (edges d bs rank) t = ends.map (fun b => rank (d.start b)) := by
    rw [endsAt,edges,List.filter_map,List.map_map]; rfl
  have be : bornAt (edges d bs rank) t = born.map (fun b => rank (d.stop b)) := by
    rw [bornAt,edges,List.filter_map,List.map_map]; rfl
  have ic : incoming (edges d bs rank) t = ends.length := by
    rw [incoming,edges,List.countP_map,List.countP_eq_length_filter]
    congr 1
  have oc : outgoing (edges d bs rank) t = born.length := by
    rw [outgoing,edges,List.countP_map,List.countP_eq_length_filter]
    congr 1
  have total := (v.interior t lt ut).2.2
  rw [ic,oc] at total
  have lo : d.start r < coord t := by
    rw [← enc.beginCoord]
    exact enc.strict 0 t lt (by omega)
  have hi : coord t < d.stop r := by
    rw [← enc.endCoord]
    exact enc.strict t (m+1) (by omega) (by omega)
  have left : d.active (coord t - 1) r := by unfold Axis.active; omega
  have right : d.active (coord t) r := by unfold Axis.active; omega
  have em (b : Box) : b ∈ ends ↔ b ∈ bs ∧
      d.active (coord t - 1) b ∧ ¬ d.active (coord t) b := by
    simp only [ends,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨hb,e⟩
      have q := enc.stop b hb
      rw [e] at q
      have p := d.width_pos (h.inside b hb).1
      refine ⟨hb,?_⟩
      unfold Axis.active
      unfold stop at *
      omega
    · rintro ⟨hb,p⟩
      have w : d.stop b = coord t := by unfold Axis.active at p; omega
      exact ⟨hb,w ▸ enc.inverse t (by omega)⟩
  have bm (b : Box) : b ∈ born ↔ b ∈ bs ∧
      d.active (coord t) b ∧ ¬ d.active (coord t - 1) b := by
    simp only [born,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨hb,e⟩
      have q := enc.start b hb
      rw [e] at q
      have p := d.width_pos (h.inside b hb).1
      refine ⟨hb,?_⟩
      unfold Axis.active stop
      omega
    · rintro ⟨hb,p⟩
      have w : d.start b = coord t := by unfold Axis.active at p; omega
      exact ⟨hb,w ▸ enc.inverse t (by omega)⟩
  rw [banned,ee,be]
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.length_map,decide_eq_true_eq] at bad
  rcases bad with (⟨⟨k,l⟩,u⟩|⟨⟨k,l⟩,u⟩)
  · have big := assembled h d left right em bm List.filter_sublist k (by omega)
    apply Nat.not_le_of_gt (by decide : 4 < 5) (Nat.le_trans (big ?_) l)
    intro a ha b hb
    have x := (List.mem_filter.mp ha)
    have y := (List.mem_filter.mp hb)
    refine ⟨(enc.start a x.1).symm.trans ((congrArg coord
      ((beq_iff_eq.mp x.2).trans (beq_iff_eq.mp y.2).symm)).trans (enc.start b y.1)),
      (enc.stop a x.1).symm.trans ((congrArg coord (same u ha hb)).trans (enc.stop b y.1))⟩
  · have big := assembled h d right left bm em List.filter_sublist k (by omega)
    apply Nat.not_le_of_gt (by decide : 4 < 5) (Nat.le_trans (big ?_) l)
    intro a ha b hb
    have x := (List.mem_filter.mp ha)
    have y := (List.mem_filter.mp hb)
    refine ⟨(enc.start a x.1).symm.trans ((congrArg coord (same u ha hb)).trans (enc.start b y.1)),
      (enc.stop a x.1).symm.trans ((congrArg coord
      ((beq_iff_eq.mp x.2).trans (beq_iff_eq.mp y.2).symm)).trans (enc.stop b y.1))⟩

end Transition

theorem Layout.no_small_transition {r : Box} {bs : List Box} (h : Layout r bs)
    (_nc : Uncut r bs) (d : Axis) {m : Nat} {rank coord : Nat → Nat}
    (enc : Graph.Encoding r bs d m rank coord) (v : Graph.Valid m (Graph.edges d bs rank)) :
    Graph.Clean m (Graph.edges d bs rank) :=
  Transition.clean h d enc v

end Mondrian
