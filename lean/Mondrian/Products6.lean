import Mondrian.ProductCheck
open Mondrian.Terminal.Join
namespace Mondrian.Terminal.Products6
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
def D : Nat := 720
def V : Nat := 62208000
def T : Nat := 57953201611271925373278879744000000000000000000
def a0 : Entry := ⟨0, [288, 288, 432, 432, 432, 720]⟩
def a1 : Entry := ⟨1, [360, 360, 360, 360, 720, 720]⟩
def a2 : Entry := ⟨2, [720, 720, 720, 720, 720, 720]⟩
def b6_0 : One := ⟨0, 0, 4814694242058240, 4814694242058240, [a0]⟩
def b6_1 : One := ⟨1, 1, 8707129344000000, 8707129344000000, [a1]⟩
def b6_2 : One := ⟨2, 2, 139314069504000000, 139314069504000000, [a2]⟩
def b5_0 : Two := ⟨0, 0, 4814694242058240, 4814694242058240, [b6_0]⟩
def b5_1 : Two := ⟨1, 2, 8707129344000000, 139314069504000000, [b6_1, b6_2]⟩
def b4_0 : Three := ⟨0, 0, 4814694242058240, 4814694242058240, [b5_0]⟩
def b4_1 : Three := ⟨1, 2, 8707129344000000, 139314069504000000, [b5_1]⟩
def b3_0 : Four := ⟨0, 2, 2786281390080, 15045919506432000000, [b4_0, b4_1]⟩
def roots : List Four := [b3_0]
theorem validates : roots.all Inspect.valid = true := by decide +kernel
def pages : List (List (Triple Three)) := []
theorem covers : start T roots = pages.flatten := by rfl
theorem passes : Passed T V D pages := by
  exact Passed.nil
end Mondrian.Terminal.Products6
