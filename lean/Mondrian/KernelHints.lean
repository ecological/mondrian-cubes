import Mondrian.Run

/-! The ordinary sort uses a well-founded recursion whose reductions
can become stuck in the kernel. Use a structurally recursive sort on
the short lists of edge lengths and prove agreement with the verifier. -/
namespace Mondrian.Graph.KernelHints

private def place (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::xs => if a ≤ b then a::b::xs else b :: place a xs

private theorem placed (a : Nat) (xs : List Nat) :
    (place a xs).Perm (a::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b xs ih =>
    rw [place]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap _ _ _)

private theorem ordered (a : Nat) {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    (place a xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [place]
  | cons b xs ih =>
    have p := List.pairwise_cons.mp h
    rw [place]
    split
    · rename_i e
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact e
      exact Nat.le_trans e (p.1 _ m)
    · rename_i e
      refine List.pairwise_cons.mpr ⟨?_,ih p.2⟩
      intro x hx
      rcases List.mem_cons.mp ((placed a xs).mem_iff.mp hx) with rfl|m
      · omega
      exact p.1 _ m

def sort : List Nat → List Nat
  | [] => []
  | a :: xs => place a (sort xs)

theorem sort_eq (xs : List Nat) : sort xs = xs.mergeSort := by
  have st : (sort xs).Pairwise (· ≤ ·) ∧ (sort xs).Perm xs := by
    induction xs with
    | nil => exact ⟨.nil,.refl _⟩
    | cons a xs ih =>
      exact ⟨ordered a ih.1, (placed a _).trans (ih.2.cons a)⟩
  have mg : xs.mergeSort.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
        (by simp only [decide_eq_true_eq]; intros; omega)
        (by simp only [Bool.or_eq_true,decide_eq_true_eq]; intros; omega) xs)
  exact (st.2.trans (List.mergeSort_perm xs _).symm).eq_of_pairwise
    (fun _ _ _ _ => Nat.le_antisymm) st.1 mg

abbrev Hint := Nat → List Edge → Array Nat

def test (n : Nat) (table : List (List Nat)) (hint : Hint) : Test :=
  fun m es => certify n m es (fun i => (hint m es)[i]?.getD 0)
    (fun ws => table.contains (sort ws))

theorem verified (n : Nat) (table : List (List Nat)) (hint : Hint)
    (h : enumerate (test n table hint) n = true) :
    ∃ f : Hint, enumerate (fun m es => checkWith n table m es (f m es)) n = true := by
  refine ⟨hint,?_⟩
  unfold test at h
  simpa only [sort_eq, checkWith] using h

/-- A key for a projection. Only the proposals are indexed by this
quantity. A collision can never bypass an integer check. -/
def key (m : Nat) (es : List Edge) : Nat :=
  es.foldl (fun a e => a*100 + e.1*10 + e.2) m

end Mondrian.Graph.KernelHints
