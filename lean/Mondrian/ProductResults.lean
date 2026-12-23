import Mondrian.Divisors
import Mondrian.ProductSound
import Mondrian.Products4
import Mondrian.Products5
import Mondrian.Products6
import Mondrian.Products7
import Mondrian.Products8
import Mondrian.Products9
import Mondrian.Products10
import Mondrian.Products11
import Mondrian.Products12
import Mondrian.Products13

/-!
Complete product join and exclusion given membership of each axis in
the stated one-dimensional lists. The proof retains all length
multiplicities and allows independent permutations of entries.
-/

namespace Mondrian.Terminal

def lists : Nat → List (List Nat)
  | 4 => Join.table Products4.roots
  | 5 => Join.table Products5.roots
  | 6 => Join.table Products6.roots
  | 7 => Join.table Products7.roots
  | 8 => Join.table Products8.roots
  | 9 => Join.table Products9.roots
  | 10 => Join.table Products10.roots
  | 11 => Join.table Products11.roots
  | 12 => Join.table Products12.roots
  | 13 => Join.table Products13.roots
  | _ => []

def ListedAxis (n : Nat) (xs : List Nat) : Prop :=
  ∃ ys, xs.Perm ys ∧ ys ∈ lists n

theorem product_exclusion {n D V : Nat} {s : Spectra} {ts : List Shape}
    (lo : 4 ≤ n) (hi : n ≤ 13) (hd : D = Grid.fact n) (hv : V = D^3 / n)
    (h : Pairing V s ts) (c : ts.Pairwise (Compatible D))
    (prodEq : s.1.prod * s.2.1.prod * s.2.2.prod = V^n)
    (hx : ListedAxis n s.1) (hy : ListedAxis n s.2.1) (hz : ListedAxis n s.2.2) : False := by
  subst V D
  have cases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
      n = 12 ∨ n = 13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Join.exclusion Products4.validates Products4.covers Products4.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products5.validates Products5.covers Products5.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products6.validates Products6.covers Products6.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products7.validates Products7.covers Products7.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products8.validates Products8.covers Products8.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products9.validates Products9.covers Products9.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products10.validates Products10.covers Products10.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products11.validates Products11.covers Products11.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products12.validates Products12.covers Products12.passes
      h c prodEq hx hy hz
  · exact Join.exclusion Products13.validates Products13.covers Products13.passes
      h c prodEq hx hy hz

end Mondrian.Terminal
