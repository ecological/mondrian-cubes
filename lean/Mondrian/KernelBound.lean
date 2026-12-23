import Mondrian.Exclusion
import Mondrian.Kernel4
import Mondrian.Kernel5
import Mondrian.Kernel6
import Mondrian.Kernel7
import Mondrian.Kernel8
import Mondrian.Kernel9
import Mondrian.Kernel10

namespace Mondrian

theorem kernel_sweeps (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 10) : Swept n := by
  have cases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Graph.Kernel4.checked
  · exact Graph.Kernel5.checked
  · exact Graph.Kernel6.checked
  · exact Graph.Kernel7.checked
  · exact Graph.Kernel8.checked
  · exact Graph.Kernel9.checked
  · exact Graph.Kernel10.checked

theorem Layout.kernel_lower_bound {r : Box} {bs : List Box} (h : Layout r bs) :
    11 ≤ bs.length := by
  obtain ⟨_,xs,g,sub,nc,lo⟩ := h.uncut_sublayout
  have le := sub.length_le
  by_cases small : xs.length ≤ 10
  · exact False.elim (no_layout_of_sweep g nc lo (by omega) (kernel_sweeps _ lo small))
  omega

end Mondrian
