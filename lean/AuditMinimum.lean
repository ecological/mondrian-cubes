import Lean
import Minimum

/-! Verify the exact final types and the complete list of extra dependencies.
Audit.lean separately checks the entire kernel-only sublibrary. -/
open Lean Mondrian

example : ∀ (r : Box) (bs : List Box), Layout r bs → 14 ≤ bs.length :=
  fun _ _ h => h.fourteen_le
example : ∀ (r : Box) (bs : List Box), Layout r bs → Uncut r bs →
    4 ≤ bs.length → bs.length ≤ 13 → False := uncut_exclusion
example : (∃ L bs, Perfect L bs ∧ bs.length = 14) ∧
    (∀ L bs, Perfect L bs → 14 ≤ bs.length) := minimum_fourteen

#check uncut_exclusion
#check Layout.fourteen_le
#check minimum_fourteen
#print axioms minimum_fourteen

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ordinary := #[`propext, `Classical.choice, `Quot.sound]
  let extra := #[
    `Mondrian.sweep11._native.native_decide.ax_1_1,
    `Mondrian.sweep12._native.native_decide.ax_1_1,
    `Mondrian.sweep13._native.native_decide.ax_1_1]
  let mut count := 0
  for (name, info) in env.constants do
    let some modIdx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[modIdx.toNat]! != `Minimum then continue
    if let .axiomInfo _ := info then
      unless extra.contains name do throwError "Unexpected axiom {name}"
    unless info.isTheorem do continue
    for ax in (← collectAxioms name) do
      unless ordinary.contains ax || extra.contains ax do
        throwError "Unexpected dependency {ax} in {name}"
    count := count + 1
  let deps ← collectAxioms `Mondrian.minimum_fourteen
  for ax in extra do
    unless deps.contains ax do throwError "Expected dependency missing {ax}"
  unless count > 0 do throwError "No declarations audited"
  logInfo m!"Checked {count} theorem declarations in Minimum and {extra.size} named native checks."
