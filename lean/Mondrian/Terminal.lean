import Mondrian.Host

/-!
The last three candidate shape lists in the 4–13 enumeration can each be
ruled out by a single pair. No enumeration of positions is needed.
This module verifies the obstruction in an arbitrary rectangular host.
It does not assert that the enumeration produced all possible lists.
-/

namespace Mondrian.Terminal

abbrev Shape := Nat × Nat × Nat

/-- A common axis relabeling for the whole candidate list. -/
inductive Axes where
  | xyz | xzy | yxz | yzx | zxy | zyx

def Axes.apply (p : Axes) (a : Shape) : Shape :=
  let (x,y,z) := a
  match p with
  | .xyz => (x,y,z)
  | .xzy => (x,z,y)
  | .yxz => (y,x,z)
  | .yzx => (y,z,x)
  | .zxy => (z,x,y)
  | .zyx => (z,y,x)

/-- A piece has the prescribed fractions of each host dimension.
Cross multiplication allows any integer host dimensions. -/
def Matches (r b : Box) (D : Nat) (a : Shape) : Prop :=
  D * b.dx = r.dx * a.1 ∧ D * b.dy = r.dy * a.2.1 ∧ D * b.dz = r.dz * a.2.2

/-- The listed shapes all occur, in any order. The layout may even have
other pieces. Positions and the choice of host origin are unrestricted. -/
def Realizes (r : Box) (bs : List Box) (D : Nat) (table : List Shape) : Prop :=
  ∃ p : Axes, ∀ a ∈ table, ∃ b ∈ bs, Matches r b D (p.apply a)

/-- Distinct shapes must fit side by side in at least one direction. -/
def Compatible (D : Nat) (a b : Shape) : Prop :=
  a = b ∨ a.1 + b.1 ≤ D ∨ a.2.1 + b.2.1 ≤ D ∨ a.2.2 + b.2.2 ≤ D

instance (D : Nat) (a b : Shape) : Decidable (Compatible D a b) := by
  unfold Compatible
  infer_instance

private theorem unpermute {D : Nat} (p : Axes) (a b : Shape)
    (c : Compatible D (p.apply a) (p.apply b)) : Compatible D a b := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨u,v,w⟩ := b
  cases p <;> simp only [Compatible, Axes.apply, Prod.mk.injEq] at * <;> omega

private theorem fit {R D a b x y : Nat} (pos : 0 < R) (ha : D*a = R*x)
    (hb : D*b = R*y) (le : a + b ≤ R) : x + y ≤ D := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, ← ha, ← hb, ← Nat.mul_add, Nat.mul_comm R D]
  exact Nat.mul_le_mul_left D le

theorem compatible {r : Box} {bs : List Box} (h : Layout r bs)
    {a b : Shape} {D : Nat} {u v : Box} (hu : u ∈ bs) (hv : v ∈ bs)
    (ma : Matches r u D a) (mb : Matches r v D b) : Compatible D a b := by
  obtain ⟨px,py,pz⟩ := h.positive
  by_cases e : v = u
  · subst v
    left
    exact Prod.ext (Nat.mul_left_cancel px (ma.1.symm.trans mb.1))
      (Prod.ext (Nat.mul_left_cancel py (ma.2.1.symm.trans mb.2.1))
        (Nat.mul_left_cancel pz (ma.2.2.symm.trans mb.2.2)))
  have sep := (List.pairwise_cons.mp (h.apart.perm (List.perm_cons_erase hu)
    (by intro x y hxy; unfold Apart at *; omega))).1 v ((List.mem_erase_of_ne e).mpr hv)
  have U := h.inside u hu
  have V := h.inside v hv
  unfold InHost at U V
  have sums : u.dx + v.dx ≤ r.dx ∨ u.dy + v.dy ≤ r.dy ∨ u.dz + v.dz ≤ r.dz := by
    unfold Apart at sep
    omega
  right
  exact sums.imp (fit px ma.1 mb.1) (Or.imp (fit py ma.2.1 mb.2.1) (fit pz ma.2.2 mb.2.2))

theorem Realizes.pairwise {r : Box} {bs : List Box} {D : Nat} {table : List Shape}
    (e : Realizes r bs D table) (h : Layout r bs) : table.Pairwise (Compatible D) := by
  obtain ⟨p, lookup⟩ := e
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj _
  obtain ⟨u,hu,ma⟩ := lookup _ (List.getElem_mem hi)
  obtain ⟨v,hv,mb⟩ := lookup _ (List.getElem_mem hj)
  exact unpermute p _ _ (compatible h hu hv ma mb)

/- The triples use precisely the n! units of boxes_n.txt emitted by
minimum/combine.py. In the comments, rows are numbered starting at one. -/

def table9 : List Shape := [
  (60480, 241920, 362880),
  (60480, 362880, 241920),
  (120960, 120960, 362880),
  (120960, 181440, 241920),
  (181440, 120960, 241920),
  (181440, 241920, 120960),
  (241920, 60480, 362880),
  (241920, 181440, 120960),
  (362880, 60480, 241920)]

/-- Rows 2 and 9 force an overlap. -/
theorem obstruction9 : ¬ table9.Pairwise (Compatible 362880) := by
  decide +kernel

def table10 : List Shape := [
  (604800, 2177280, 3628800),
  (604800, 3628800, 2177280),
  (1209600, 1088640, 3628800),
  (1209600, 3628800, 1088640),
  (1814400, 725760, 3628800),
  (1814400, 3628800, 725760),
  (2419200, 1088640, 1814400),
  (2419200, 1814400, 1088640),
  (3628800, 725760, 1814400),
  (3628800, 1814400, 725760)]

/-- Rows 1 and 10 force an overlap. -/
theorem obstruction10 : ¬ table10.Pairwise (Compatible 3628800) := by
  decide +kernel

def table12 : List Shape := [
  (59875200, 319334400, 479001600),
  (59875200, 479001600, 319334400),
  (119750400, 159667200, 479001600),
  (119750400, 479001600, 159667200),
  (179625600, 106444800, 479001600),
  (179625600, 159667200, 319334400),
  (239500800, 159667200, 239500800),
  (239500800, 479001600, 79833600),
  (359251200, 53222400, 479001600),
  (359251200, 106444800, 239500800),
  (359251200, 159667200, 159667200),
  (359251200, 319334400, 79833600)]

/-- Rows 8 and 9 force an overlap. -/
theorem obstruction12 : ¬ table12.Pairwise (Compatible 479001600) := by
  decide +kernel

theorem excluded {r : Box} {bs : List Box} (h : Layout r bs) :
    ¬ (Realizes r bs 362880 table9 ∨ Realizes r bs 3628800 table10 ∨
        Realizes r bs 479001600 table12) := by
  rintro (e | e | e)
  · exact obstruction9 (e.pairwise h)
  · exact obstruction10 (e.pairwise h)
  · exact obstruction12 (e.pairwise h)

end Mondrian.Terminal
