import Lean
import Mondrian

/-! Audit every theorem in the library, including private helpers.
Check that the named conclusions have exactly the advertised types. -/
open Lean Mondrian

example : ∃ bs : List Box, bs.length = 14 ∧ Perfect 2520 bs := exists_fourteen
example : family14.length = 2 ∧ family14.Pairwise Separated := family14_separated
example : family15.length = 8 ∧ family15.Pairwise Separated := family15_separated
example : NoSpan 514080 cube51 := cube51_noSpan
example : ∀ (r : Box) (bs : List Box), Layout r bs → 11 ≤ bs.length :=
  fun _ _ h => h.kernel_lower_bound
example : UncutExclusion → Minimum 14 := minimum_of_exclusion

#check Perfect.four_le
#check Layout.factorial_grid
#check Graph.enumerate_sound
#check Graph.certify_sound
#check Terminal.product_exclusion
#check exclusion_of_sweeps
#check Layout.kernel_lower_bound
#print axioms Layout.kernel_lower_bound
#check eight_le_of_noSpan
#check Layout.uncut_sublayout
#check class_14_1_irreducible
#check class_14_2_irreducible
#check class_15_1_irreducible
#check class_15_2_irreducible
#check realize14
#check realize15
#check cube51_certified
#check minimum_of_exclusion

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in env.constants do
    let some modIdx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    unless (`Mondrian).isPrefixOf modName do continue
    if let .axiomInfo _ := info then
      throwError "Local axiom {name}"
    unless info.isTheorem do continue
    let deps ← collectAxioms name
    for ax in deps do
      unless allowed.contains ax do
        throwError "Unexpected dependency {ax} in {name}"
    count := count + 1
  unless count > 0 do throwError "No declarations audited"
  logInfo m!"Passed. Checked {count} theorem declarations, including generated helpers."
