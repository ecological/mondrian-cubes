import Mondrian.Data
import Mondrian.Perfect

/-! Concrete witnesses. The kernel reduces every finite check on the actual data. -/
namespace Mondrian

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem class_14_1_perfect : Perfect 2520 class_14_1 := by
  apply of_checks <;> decide +kernel

theorem class_14_1_noCut : NoCut 2520 class_14_1 := by
  apply noCut_of_starts class_14_1_perfect <;> decide +kernel

theorem class_14_2_perfect : Perfect 5040 class_14_2 := by
  apply of_checks <;> decide +kernel

theorem class_14_2_noCut : NoCut 5040 class_14_2 := by
  apply noCut_of_starts class_14_2_perfect <;> decide +kernel

theorem class_15_1_perfect : Perfect 360 class_15_1 := by
  apply of_checks <;> decide +kernel

theorem class_15_1_noCut : NoCut 360 class_15_1 := by
  apply noCut_of_starts class_15_1_perfect <;> decide +kernel

theorem class_15_2_perfect : Perfect 540 class_15_2 := by
  apply of_checks <;> decide +kernel

theorem class_15_2_noCut : NoCut 540 class_15_2 := by
  apply noCut_of_starts class_15_2_perfect <;> decide +kernel

theorem cut_1_x_perfect : Perfect 1080 cut_1_x := by
  apply of_checks <;> decide +kernel

theorem cut_1_x_hasCut : ¬ NoCut 1080 cut_1_x := by
  intro h
  have missing : ¬ (∃ c ∈ cut_1_x, c.x < 1008 ∧ 1008 < c.x + c.dx) := by
    decide +kernel
  exact missing (h 1008 (by decide) (by decide)).1

theorem cut_1_y_perfect : Perfect 12600 cut_1_y := by
  apply of_checks <;> decide +kernel

theorem cut_1_y_hasCut : ¬ NoCut 12600 cut_1_y := by
  intro h
  have missing : ¬ (∃ c ∈ cut_1_y, c.y < 11760 ∧ 11760 < c.y + c.dy) := by
    decide +kernel
  exact missing (h 11760 (by decide) (by decide)).2.1

theorem cut_1_z_perfect : Perfect 1260 cut_1_z := by
  apply of_checks <;> decide +kernel

theorem cut_1_z_hasCut : ¬ NoCut 1260 cut_1_z := by
  intro h
  have missing : ¬ (∃ c ∈ cut_1_z, c.z < 1176 ∧ 1176 < c.z + c.dz) := by
    decide +kernel
  exact missing (h 1176 (by decide) (by decide)).2.2

theorem cut_2_x_perfect : Perfect 2520 cut_2_x := by
  apply of_checks <;> decide +kernel

theorem cut_2_x_hasCut : ¬ NoCut 2520 cut_2_x := by
  intro h
  have missing : ¬ (∃ c ∈ cut_2_x, c.x < 2352 ∧ 2352 < c.x + c.dx) := by
    decide +kernel
  exact missing (h 2352 (by decide) (by decide)).1

theorem cut_2_y_perfect : Perfect 75600 cut_2_y := by
  apply of_checks <;> decide +kernel

theorem cut_2_y_hasCut : ¬ NoCut 75600 cut_2_y := by
  intro h
  have missing : ¬ (∃ c ∈ cut_2_y, c.y < 70560 ∧ 70560 < c.y + c.dy) := by
    decide +kernel
  exact missing (h 70560 (by decide) (by decide)).2.1

theorem cut_2_z_perfect : Perfect 25200 cut_2_z := by
  apply of_checks <;> decide +kernel

theorem cut_2_z_hasCut : ¬ NoCut 25200 cut_2_z := by
  intro h
  have missing : ¬ (∃ c ∈ cut_2_z, c.z < 23520 ∧ 23520 < c.z + c.dz) := by
    decide +kernel
  exact missing (h 23520 (by decide) (by decide)).2.2

theorem cube51_perfect : Perfect 514080 cube51 := by
  apply of_checks <;> decide +kernel

theorem cube51_noCut : NoCut 514080 cube51 := by
  apply noCut_of_starts cube51_perfect <;> decide +kernel

theorem cube51_noSpan : NoSpan 514080 cube51 := by
  unfold NoSpan
  decide +kernel

theorem exists_fourteen : ∃ bs : List Box, bs.length = 14 ∧ Perfect 2520 bs :=
  ⟨class_14_1, rfl, class_14_1_perfect⟩

end Mondrian
