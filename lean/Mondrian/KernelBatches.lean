import Mondrian.KernelHints

/-! Expose a bounded number of initial sweep levels. A batch proof
checks one part of that frontier. The coverage equality verifies that
the batches partition the original enumeration, in order. -/
namespace Mondrian.Graph.KernelHints

structure State where
  i : Nat
  left : Nat
  live : List Nat
  old : List Edge
  fuel : Nat
  deriving DecidableEq

def check (p : Test) (s : State) := sweep p s.i s.left s.live s.old s.fuel

def advance (s : State) : List State :=
  match s.fuel with
  | 0 => [s]
  | fuel+1 =>
    if s.left == 0 then [s]
    else
      (splits s.live).flatMap fun (killed,keep) =>
        if killed.isEmpty || keep.isEmpty then []
        else
          (List.range s.left).flatMap fun a =>
            let k := a+1
            if k + killed.length < 3 then []
            else [⟨s.i+1,s.left-k,List.replicate k s.i ++ keep,close s.i killed ++ s.old,fuel⟩]

theorem advance_eq (p : Test) (s : State) : (advance s).all (check p) = check p s := by
  rcases s with ⟨i,left,live,old,fuel⟩
  cases fuel with
  | zero => simp [advance]
  | succ fuel =>
    by_cases z : left == 0
    · simp [advance,z]
    simp only [advance, z, Bool.false_eq_true, if_false, List.all_flatMap]
    conv => rhs; unfold check; rw [sweep]; simp only [z,Bool.false_eq_true,if_false]
    apply List.all_congr rfl
    rintro ⟨killed,keep⟩
    by_cases e : killed.isEmpty || keep.isEmpty
    · simp [e]
    simp only [e,Bool.false_eq_true,if_false,Bool.false_or,List.all_flatMap]
    apply List.all_congr rfl
    intro a
    by_cases h : a + 1 + killed.length < 3 <;> simp [h,check]

/-- Stop subdividing small subtrees. The cutoff affects memory and time
only, because a stopped state retains all its descendants in the check. -/
def expand (s : State) : List State :=
  if s.i = 1 ∨ (3 ≤ s.left ∧ 8 ≤ s.left + s.live.length) then advance s else [s]

theorem expand_eq (p : Test) (s : State) : (expand s).all (check p) = check p s := by
  unfold expand
  split
  · exact advance_eq p s
  · simp

def frontier (n : Nat) : Nat → List State
  | 0 => (List.range (n-1)).map fun a =>
    let k := a+2
    ⟨1,n-k,List.replicate k 0,[],n-k⟩
  | d+1 => (frontier n d).flatMap expand

theorem frontier_eq (n d : Nat) (p : Test) :
    (frontier n d).all (check p) = enumerate p n := by
  induction d with
  | zero => rw [frontier,List.all_map]; rfl
  | succ d ih => simp only [frontier,List.all_flatMap,expand_eq,ih]

theorem pass {p : Test} {xs : List State} {rest : List (List State)}
    (a : xs.all (check p) = true)
    (b : rest.flatten.all (check p) = true) :
    (xs::rest).flatten.all (check p) = true := by
  rw [List.flatten_cons,List.all_append,a,b]
  rfl

theorem batches (n : Nat) (table : List (List Nat)) (hint : Hint)
    {depth : Nat} {pages : List (List State)}
    (cover : frontier n depth = pages.flatten)
    (ok : pages.flatten.all (check (test n table hint)) = true) :
    ∃ f : Hint, enumerate (fun m es => checkWith n table m es (f m es)) n = true := by
  apply verified n table hint
  rw [← frontier_eq n depth,cover]
  exact ok

end Mondrian.Graph.KernelHints
