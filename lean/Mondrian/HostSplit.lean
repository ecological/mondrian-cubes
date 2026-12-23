import Mondrian.Host

namespace Mondrian

private theorem filter_lengths (bs : List Box) (p : Box → Bool) :
    (bs.filter p).length + (bs.filter (fun b => !(p b))).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases hb : p b <;> simp only [List.filter_cons, hb, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

/-- At a complete cut every box is wholly on one side. Filtering by its
lower endpoint gives two positive hosts with their own exact covers. -/
theorem split_host {r : Box} {bs : List Box} (h : Layout r bs) (cut : ¬ Uncut r bs) :
    ∃ (u v : Box) (xs ys : List Box), List.Sublist xs bs ∧ List.Sublist ys bs ∧
      xs.length + ys.length = bs.length ∧ Positive u ∧ Positive v ∧
      (∀ b ∈ xs, InHost u b) ∧ (∀ b ∈ ys, InHost v b) ∧ Fills u xs ∧ Fills v ys := by
  have pos := h.positive
  unfold Positive at pos
  unfold Uncut at cut
  rw [Classical.not_and_iff_not_or_not, Classical.not_and_iff_not_or_not] at cut
  simp only [Classical.not_forall, not_exists, not_and] at cut
  rcases cut with ⟨t, lo, hi, nc⟩ | ⟨t, lo, hi, nc⟩ | ⟨t, lo, hi, nc⟩
  case' inl =>
    refine ⟨{ r with dx := t - r.x }, { r with x := t, dx := r.x + r.dx - t },
      _, _, List.filter_sublist, List.filter_sublist,
      filter_lengths bs (fun b => decide (b.x < t)), ?_⟩
  case' inr.inl =>
    refine ⟨{ r with dy := t - r.y }, { r with y := t, dy := r.y + r.dy - t },
      _, _, List.filter_sublist, List.filter_sublist,
      filter_lengths bs (fun b => decide (b.y < t)), ?_⟩
  case' inr.inr =>
    refine ⟨{ r with dz := t - r.z }, { r with z := t, dz := r.z + r.dz - t },
      _, _, List.filter_sublist, List.filter_sublist,
      filter_lengths bs (fun b => decide (b.z < t)), ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Positive]; omega
    · simp only [Positive]; omega
    all_goals try
      intro b hb
      obtain ⟨hb, hs⟩ := List.mem_filter.mp hb
      have inside := h.inside b hb
      have sep := nc b hb
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hs
      refine ⟨inside.1, ?_⟩
      unfold InHost at inside
      dsimp
      omega
    all_goals
      intro i j k hp
      simp only [Contains] at hp
      obtain ⟨b, hb, hc⟩ := h.covers i j k (by unfold Contains; omega)
      refine ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, hc⟩
      have sep := nc b hb
      unfold Contains at hc
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega

end Mondrian
