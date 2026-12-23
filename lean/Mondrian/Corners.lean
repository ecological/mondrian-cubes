import Mondrian.Basic

/-! Two elementary counting bounds. Only the grid and disjointness hypotheses
needed by each argument are imposed. Equal volume and shape are immaterial. -/
namespace Mondrian

private abbrev Cell := Nat × Nat × Nat

private def hits (b : Box) (p : Cell) := Contains b p.1 p.2.1 p.2.2

/-- Each sampled cell needs a different box. Remove one owner at a time. -/
private theorem count_cells (ps : List Cell) (bs : List Box)
    (found : ∀ p ∈ ps, ∃ b ∈ bs, hits b p)
    (sep : ps.Pairwise (fun p q => ∀ b ∈ bs, hits b p → hits b q → False)) :
    ps.length ≤ bs.length := by
  induction ps generalizing bs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨b, hb, hp⟩ := found p (by simp)
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sep
    have hrest : ps.length ≤ (bs.erase b).length := by
      apply ih
      · intro q hq
        obtain ⟨c, hc, hqc⟩ := found q (List.mem_cons_of_mem _ hq)
        have hne : c ≠ b := by
          rintro rfl
          exact first q hq c hc hp hqc
        exact ⟨c, (List.mem_erase_of_ne hne).mpr hc, hqc⟩
      · exact rest.imp fun h c hc => h c (List.mem_of_mem_erase hc)
    rw [List.length_erase_of_mem hb] at hrest
    have := List.length_pos_of_mem hb
    simp only [List.length_cons]
    omega

private theorem sample_bound {L : Nat} {bs : List Box}
    (hc : Covers L bs) (ps : List Cell)
    (bounds : ∀ p ∈ ps, p.1 < L ∧ p.2.1 < L ∧ p.2.2 < L)
    (sep : ps.Pairwise (fun p q => ∀ b ∈ bs, hits b p → hits b q → False)) :
    ps.length ≤ bs.length := by
  refine count_cells ps bs ?_ sep
  intro p hp
  obtain ⟨hx, hy, hz⟩ := bounds p hp
  obtain ⟨b, hb, h, _⟩ := hc _ _ _ hx hy hz
  exact ⟨b, hb, h⟩

/-- No box of a no-span tiling can contain two corner cells. -/
theorem eight_le_of_noSpan {L : Nat} {bs : List Box}
    (hL : 0 < L) (hc : Covers L bs) (hs : NoSpan L bs) :
    8 ≤ bs.length := by
  let e := L - 1
  refine sample_bound hc [(0,0,0), (0,0,e), (0,e,0), (0,e,e),
                         (e,0,0), (e,0,e), (e,e,0), (e,e,e)] ?_ ?_
  · simp [e, hL, Nat.sub_lt hL (by decide : 0 < 1)]
  · simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
      List.Pairwise.nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals
      intro b hb h₁ h₂
      have h := hs b hb
      simp only [hits, Contains, e] at h₁ h₂
      omega


/-- A slab crossing both transverse directions would give a complete cut at
one of its endpoints. If both endpoints were exterior, there would be no
room for the other boxes. -/
private theorem exclude_slab {L : Nat} {bs : List Box} {b : Box}
    (hn : 2 ≤ bs.length) (hb : b ∈ bs)
    (x d : Box → Nat)
    (bounds : ∀ a ∈ bs, 0 < d a ∧ x a + d a ≤ L)
    (crosses : ∀ t, 0 < t → t < L → ∃ c ∈ bs, x c < t ∧ t < x c + d c)
    (separated : ∀ c ∈ bs.erase b, x c + d c ≤ x b ∨ x b + d b ≤ x c) :
    False := by
  obtain ⟨hpos, hstop⟩ := bounds b hb
  have no_cross (t : Nat) (ht : 0 < t) (hu : t < L)
      (hend : t = x b ∨ t = x b + d b) : False := by
    obtain ⟨c, hmem, ha, hz⟩ := crosses t ht hu
    have hne : c ≠ b := by rintro rfl; omega
    have := separated c ((List.mem_erase_of_ne hne).mpr hmem)
    omega
  have hx : x b = 0 := by
    by_cases e : x b = 0
    · exact e
    · exact False.elim (no_cross (x b) (by omega) (by omega) (.inl rfl))
  have hd : x b + d b = L := by
    by_cases e : x b + d b = L
    · exact e
    · exact False.elim (no_cross (x b + d b) (by omega) (by omega) (.inr rfl))
  have hlen : 0 < (bs.erase b).length := by rw [List.length_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hlen
  have h := separated c hc
  have h' := bounds c (List.mem_of_mem_erase hc)
  omega

/-- Each pair of coordinate axes includes at least one that the box
does not span. -/
theorem no_double_span {L : Nat} {bs : List Box}
    (hn : 2 ≤ bs.length) (hin : ∀ b ∈ bs, Inside L b)
    (hap : bs.Pairwise Apart) (hcut : NoCut L bs)
    (b : Box) (hb : b ∈ bs) :
    (b.dx < L ∨ b.dy < L) ∧ (b.dx < L ∨ b.dz < L) ∧ (b.dy < L ∨ b.dz < L) := by
  have hsep : ∀ c ∈ bs.erase b, Apart b c :=
    (List.pairwise_cons.mp (hap.perm (List.perm_cons_erase hb)
      (by intro a c h; unfold Apart at *; omega))).1
  have hbin := hin b hb
  unfold Inside at hbin
  -- A box spanning two axes would force every other box to be
  -- separated along the third axis, contradicting the slab lemma.
  have sepX : ¬(∀ c ∈ bs.erase b, c.x + c.dx ≤ b.x ∨ b.x + b.dx ≤ c.x) :=
    exclude_slab hn hb Box.x Box.dx
      (fun c hc => ⟨(hin c hc).1, (hin c hc).2.2.2.1⟩) (fun t a u => (hcut t a u).1)
  have sepY : ¬(∀ c ∈ bs.erase b, c.y + c.dy ≤ b.y ∨ b.y + b.dy ≤ c.y) :=
    exclude_slab hn hb Box.y Box.dy
      (fun c hc => ⟨(hin c hc).2.1, (hin c hc).2.2.2.2.1⟩) (fun t a u => (hcut t a u).2.1)
  have sepZ : ¬(∀ c ∈ bs.erase b, c.z + c.dz ≤ b.z ∨ b.z + b.dz ≤ c.z) :=
    exclude_slab hn hb Box.z Box.dz
      (fun c hc => ⟨(hin c hc).2.2.1, (hin c hc).2.2.2.2.2⟩) (fun t a u => (hcut t a u).2.2)
  refine ⟨Decidable.byContradiction (fun _h => sepZ ?_),
          Decidable.byContradiction (fun _h => sepY ?_),
          Decidable.byContradiction (fun _h => sepX ?_)⟩
  all_goals
    intro c hc
    have hcin := hin c (List.mem_of_mem_erase hc)
    have hx := hsep c hc
    unfold Inside at hcin
    unfold Apart at hx
    omega

/-- The four even-parity corners differ pairwise in two directions. Since
a box meeting any pair would span both directions, four boxes are needed. -/
theorem four_le_of_noCut {L : Nat} {bs : List Box}
    (hL : 0 < L) (hn : 2 ≤ bs.length) (hin : ∀ b ∈ bs, Inside L b)
    (hap : bs.Pairwise Apart) (hc : Covers L bs) (hcut : NoCut L bs) :
    4 ≤ bs.length := by
  let e := L - 1
  refine sample_bound hc [(0,0,0), (0,e,e), (e,0,e), (e,e,0)] ?_ ?_
  · simp [e, hL, Nat.sub_lt hL (by decide : 0 < 1)]
  · simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
      List.Pairwise.nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals
      intro b hb h₁ h₂
      have h := no_double_span hn hin hap hcut b hb
      simp only [hits, Contains, e] at h₁ h₂
      omega

end Mondrian
