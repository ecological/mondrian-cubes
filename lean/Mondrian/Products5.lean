import Mondrian.ProductCheck
open Mondrian.Terminal.Join
namespace Mondrian.Terminal.Products5
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def D : Nat := 120
def V : Nat := 345600
def T : Nat := 4930246903867637760000000000
def a0 : Entry := ⟨0, [60, 60, 60, 60, 120]⟩
def a1 : Entry := ⟨1, [120, 120, 120, 120, 120]⟩
def b6_0 : One := ⟨0, 0, 1555200000, 1555200000, [a0]⟩
def b6_1 : One := ⟨1, 1, 24883200000, 24883200000, [a1]⟩
def b5_0 : Two := ⟨0, 1, 1555200000, 24883200000, [b6_0, b6_1]⟩
def b4_0 : Three := ⟨0, 1, 1555200000, 24883200000, [b5_0]⟩
def b3_0 : Four := ⟨0, 1, 1555200000, 24883200000, [b4_0]⟩
def roots : List Four := [b3_0]
theorem validates : roots.all Inspect.valid = true := by decide +kernel
def pages : List (List (Triple Three)) := []
theorem covers : start T roots = pages.flatten := by rfl
theorem passes : Passed T V D pages := by
  exact Passed.nil
end Mondrian.Terminal.Products5
