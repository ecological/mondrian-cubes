import Std

/-! Exact grid model. Points index unit cells. The lower face belongs to
the box and the upper face is excluded on each axis. -/
namespace Mondrian

structure Box where
  x : Nat
  y : Nat
  z : Nat
  dx : Nat
  dy : Nat
  dz : Nat
  deriving DecidableEq, Repr

def volume (b : Box) : Nat := b.dx * b.dy * b.dz

def Inside (L : Nat) (b : Box) : Prop :=
  0 < b.dx ∧ 0 < b.dy ∧ 0 < b.dz ∧
  b.x + b.dx ≤ L ∧ b.y + b.dy ≤ L ∧ b.z + b.dz ≤ L

def Contains (b : Box) (i j k : Nat) : Prop :=
  b.x ≤ i ∧ i < b.x + b.dx ∧
  b.y ≤ j ∧ j < b.y + b.dy ∧
  b.z ≤ k ∧ k < b.z + b.dz

def Apart (a b : Box) : Prop :=
  a.x + a.dx ≤ b.x ∨ b.x + b.dx ≤ a.x ∨
  a.y + a.dy ≤ b.y ∨ b.y + b.dy ≤ a.y ∨
  a.z + a.dz ≤ b.z ∨ b.z + b.dz ≤ a.z

def Covers (L : Nat) (bs : List Box) : Prop :=
  ∀ i j k : Nat, i < L → j < L → k < L →
    ∃ b ∈ bs, Contains b i j k ∧ ∀ c ∈ bs, Contains c i j k → c = b

def NoSpan (L : Nat) (bs : List Box) : Prop :=
  ∀ b ∈ bs, b.dx < L ∧ b.dy < L ∧ b.dz < L

def NoCut (L : Nat) (bs : List Box) : Prop :=
  ∀ t : Nat, 0 < t → t < L →
    (∃ b ∈ bs, b.x < t ∧ t < b.x + b.dx) ∧
    (∃ b ∈ bs, b.y < t ∧ t < b.y + b.dy) ∧
    (∃ b ∈ bs, b.z < t ∧ t < b.z + b.dz)

instance (L : Nat) (b : Box) : Decidable (Inside L b) := by unfold Inside; infer_instance
instance (a b : Box) : Decidable (Apart a b) := by unfold Apart; infer_instance
instance (b : Box) (i j k : Nat) : Decidable (Contains b i j k) := by unfold Contains; infer_instance
end Mondrian
