import Mondrian

/-! The largest projection sweeps are evaluated by compiled Lean.
The trust boundary is checked by AuditMinimum.lean. -/
namespace Mondrian
set_option maxHeartbeats 0

theorem sweep11 : Swept 11 := by
  apply swept_of_run
  native_decide

theorem sweep12 : Swept 12 := by
  apply swept_of_run
  native_decide

theorem sweep13 : Swept 13 := by
  apply swept_of_run
  native_decide

theorem all_sweeps (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 13) : Swept n := by
  by_cases h : n ≤ 10
  · exact kernel_sweeps n lo h
  have cases : n = 11 ∨ n = 12 ∨ n = 13 := by omega
  rcases cases with rfl|rfl|rfl
  · exact sweep11
  · exact sweep12
  · exact sweep13

theorem uncut_exclusion : UncutExclusion := exclusion_of_sweeps all_sweeps

theorem Layout.fourteen_le {r : Box} {bs : List Box} (h : Layout r bs) :
    14 ≤ bs.length := by
  obtain ⟨s,xs,g,sub,nc,lo⟩ := h.uncut_sublayout
  have le := sub.length_le
  have big : ¬ xs.length ≤ 13 := uncut_exclusion s xs g nc lo
  omega

/-- The least nontrivial number of equal-volume pairwise noncongruent
integer boxes in an axis-aligned integer cube is exactly fourteen. -/
theorem minimum_fourteen : Minimum 14 := minimum_of_exclusion uncut_exclusion

end Mondrian
