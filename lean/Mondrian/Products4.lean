import Mondrian.ProductCheck
open Mondrian.Terminal.Join
namespace Mondrian.Terminal.Products4
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def D : Nat := 24
def V : Nat := 3456
def T : Nat := 142657607172096
def a0 : Entry := ⟨0, [24, 24, 24, 24]⟩
def b6_0 : One := ⟨0, 0, 331776, 331776, [a0]⟩
def b5_0 : Two := ⟨0, 0, 331776, 331776, [b6_0]⟩
def b4_0 : Three := ⟨0, 0, 331776, 331776, [b5_0]⟩
def b3_0 : Four := ⟨0, 0, 331776, 331776, [b4_0]⟩
def roots : List Four := [b3_0]
theorem validates : roots.all Inspect.valid = true := by decide +kernel
def pages : List (List (Triple Three)) := []
theorem covers : start T roots = pages.flatten := by rfl
theorem passes : Passed T V D pages := by
  exact Passed.nil
end Mondrian.Terminal.Products4
