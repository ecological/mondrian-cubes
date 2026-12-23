import Mondrian.Host

/-! Corner counting for a rectangular host at an arbitrary origin. -/
namespace Mondrian

/-- A slab crossing both transverse directions would give a complete cut at
one of its endpoints. If both endpoints were exterior, there would be no
room for the other boxes. -/
private theorem not_alone {r : Box} {bs : List Box} {b : Box}
    (hn : 2 ≤ bs.length) (hb : b ∈ bs)
    (x d : Box → Nat)
    (bounds : ∀ a ∈ bs, x r ≤ x a ∧ 0 < d a ∧ x a + d a ≤ x r + d r)
    (crosses : ∀ t, x r < t → t < x r + d r → ∃ c ∈ bs, x c < t ∧ t < x c + d c)
    (separated : ∀ c ∈ bs.erase b, x c + d c ≤ x b ∨ x b + d b ≤ x c) :
    False := by
  have hbnd := bounds b hb
  have no_cross (t : Nat) (ht : x r < t) (hu : t < x r + d r)
      (hend : t = x b ∨ t = x b + d b) : False := by
    obtain ⟨c, hmem, ha, hz⟩ := crosses t ht hu
    have hne : c ≠ b := by rintro rfl; omega
    have := separated c ((List.mem_erase_of_ne hne).mpr hmem)
    omega
  have hx : x b = x r := by
    by_cases e : x b = x r
    · exact e
    · exact False.elim (no_cross (x b) (by omega) (by omega) (.inl rfl))
  have hd : x b + d b = x r + d r := by
    by_cases e : x b + d b = x r + d r
    · exact e
    · exact False.elim (no_cross (x b + d b) (by omega) (by omega) (.inr rfl))
  have hlen : 0 < (bs.erase b).length := by rw [List.length_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hlen
  have h := separated c hc
  have h' := bounds c (List.mem_of_mem_erase hc)
  omega

/-- No box spans two axes of a nontrivial uncut layout. -/
theorem no_double_span_in_host {r : Box} {bs : List Box}
    (h : Layout r bs) (nc : Uncut r bs) (b : Box) (hb : b ∈ bs) :
    (b.dx < r.dx ∨ b.dy < r.dy) ∧ (b.dx < r.dx ∨ b.dz < r.dz) ∧
      (b.dy < r.dy ∨ b.dz < r.dz) := by
  have hsep : ∀ c ∈ bs.erase b, Apart b c :=
    (List.pairwise_cons.mp (h.apart.perm (List.perm_cons_erase hb)
      (by intro a c hac; unfold Apart at *; omega))).1
  have hin := h.inside
  unfold InHost Positive at hin
  have hbin := hin b hb
  refine ⟨Decidable.byContradiction (fun _h =>
            not_alone (r := r) h.nontrivial hb Box.z Box.dz ?_ nc.2.2 ?_),
          Decidable.byContradiction (fun _h =>
            not_alone (r := r) h.nontrivial hb Box.y Box.dy ?_ nc.2.1 ?_),
          Decidable.byContradiction (fun _h =>
            not_alone (r := r) h.nontrivial hb Box.x Box.dx ?_ nc.1 ?_)⟩
  all_goals
    intro c hc
    first
    | have := hin c hc
      omega
    | have hcin := hin c (List.mem_of_mem_erase hc)
      have hx := hsep c hc
      unfold Apart at hx
      omega

/-- Four distinct elements of a list require four positions. -/
private theorem four_elems {bs : List Box} {a b c d : Box}
    (ha : a ∈ bs) (hb : b ∈ bs) (hc : c ∈ bs) (hd : d ∈ bs)
    (hab : b ≠ a) (hac : c ≠ a) (had : d ≠ a)
    (hbc : c ≠ b) (hbd : d ≠ b) (hcd : d ≠ c) : 4 ≤ bs.length := by
  have hm := (List.mem_erase_of_ne hab).mpr hb
  have hn := (List.mem_erase_of_ne hbc).mpr ((List.mem_erase_of_ne hac).mpr hc)
  have hp := (List.mem_erase_of_ne hcd).mpr ((List.mem_erase_of_ne hbd).mpr
    ((List.mem_erase_of_ne had).mpr hd))
  have := List.length_pos_of_mem hp
  rw [List.length_erase_of_mem hn, List.length_erase_of_mem hm, List.length_erase_of_mem ha] at this
  omega

/-- The four even-parity corner cells differ pairwise in two directions,
so no single piece can own two of them. -/
theorem four_le_of_uncut {r : Box} {bs : List Box}
    (h : Layout r bs) (nc : Uncut r bs) : 4 ≤ bs.length := by
  have pos := h.positive
  unfold Positive at pos
  let X := r.x + r.dx - 1
  let Y := r.y + r.dy - 1
  let Z := r.z + r.dz - 1
  obtain ⟨a, ha, pa⟩ := h.covers r.x r.y r.z (by unfold Contains; omega)
  obtain ⟨b, hb, pb⟩ := h.covers r.x Y Z (by unfold Contains; omega)
  obtain ⟨c, hc, pc⟩ := h.covers X r.y Z (by unfold Contains; omega)
  obtain ⟨d, hd, pd⟩ := h.covers X Y r.z (by unfold Contains; omega)
  unfold Contains at pa pb pc pd
  have ns := no_double_span_in_host h nc
  apply four_elems ha hb hc hd
  · intro e; subst b; have := (ns a ha).2.2; omega
  · intro e; subst c; have := (ns a ha).2.1; omega
  · intro e; subst d; have := (ns a ha).1; omega
  · intro e; subst c; have := (ns b hb).1; omega
  · intro e; subst d; have := (ns b hb).2.1; omega
  · intro e; subst d; have := (ns c hc).2.2; omega

end Mondrian
