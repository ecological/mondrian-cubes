import Mondrian.Graph
import Mondrian.Transition
import Mondrian.Run
import Mondrian.ProductResults
import Mondrian.Reduction

/-! Connect the complete graph sweep to the shape obstruction. -/
namespace Mondrian
open Graph Terminal

/-- Only a successful finite sweep is required. The source of the hints is immaterial. -/
def Swept (n : Nat) : Prop :=
  ∃ hint : Nat → List Edge → Array Nat,
    enumerate (fun m es => checkWith n (lists n) m es (hint m es)) n = true

theorem swept_of_run {n : Nat} (pass : run n (lists n) = true) : Swept n :=
  ⟨newton,pass⟩

theorem Layout.listed_axis {r : Box} {bs : List Box} (h : Layout r bs)
    (nc : Uncut r bs) (d : Axis) (p : Swept bs.length) :
    ListedAxis bs.length (bs.map (d.unitWidth (Grid.fact bs.length) r)) := by
  obtain ⟨m,rank,coord,enc,v⟩ := project h nc d
  have clean := h.no_small_transition nc d enc v
  obtain ⟨hint,ok⟩ := p
  have len : (edges d bs rank).length = bs.length := List.length_map _
  obtain ⟨es,pm,pass⟩ := enumerate_sound (test := fun m es =>
    checkWith bs.length (lists bs.length) m es (hint m es)) v clean (by rw [len]; exact ok)
  unfold checkWith at pass
  obtain ⟨ws,mem,eq⟩ := certify_sound h nc d enc v pm pass
  exact ⟨ws.mergeSort, eq.trans (List.mergeSort_perm ws _).symm, List.contains_iff_mem.mp mem⟩

theorem no_layout_of_sweep {r : Box} {bs : List Box} (h : Layout r bs)
    (nc : Uncut r bs) (lo : 4 ≤ bs.length) (hi : bs.length ≤ 13) (p : Swept bs.length) :
    False := by
  have vol : Layout.blockVolume bs.length = (Grid.fact bs.length)^3 / bs.length := by
    simp only [Layout.blockVolume,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact product_exclusion lo hi rfl vol h.shape_pairing h.shape_compatible h.spectrum_product
    (h.listed_axis nc .x p) (h.listed_axis nc .y p) (h.listed_axis nc .z p)

theorem exclusion_of_sweeps (s : ∀ n, 4 ≤ n → n ≤ 13 → Swept n) : UncutExclusion :=
  fun _ _ h nc lo hi => no_layout_of_sweep h nc lo hi (s _ lo hi)

end Mondrian
