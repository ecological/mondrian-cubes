import Mondrian.Proposal

/-! The projection graph of a layout is a list of directed edges.
Repeated edges are retained. Vertices 0 and m + 1 are the host faces. -/
namespace Mondrian.Graph

abbrev Edge := Nat × Nat

def edge (d : Axis) (rank : Nat → Nat) (b : Box) : Edge :=
  (rank (d.start b), rank (d.stop b))

def edges (d : Axis) (bs : List Box) (rank : Nat → Nat) : List Edge :=
  bs.map (edge d rank)

def incoming (es : List Edge) (t : Nat) : Nat :=
  es.countP (fun e => decide (e.2 = t))

def outgoing (es : List Edge) (t : Nat) : Nat :=
  es.countP (fun e => decide (e.1 = t))

def active (es : List Edge) (t : Nat) : Nat :=
  es.countP (fun e => decide (e.1 ≤ t ∧ t < e.2))

structure Valid (m : Nat) (es : List Edge) : Prop where
  ordered : ∀ e ∈ es, e.1 < e.2 ∧ e.2 ≤ m + 1
  interior : ∀ t, 0 < t → t ≤ m →
    1 ≤ incoming es t ∧ 1 ≤ outgoing es t ∧ 3 ≤ incoming es t + outgoing es t
  crossing : ∀ t, 0 < t → t ≤ m → ∃ e ∈ es, e.1 < t ∧ t < e.2
  slabs : ∀ t, t ≤ m → 2 ≤ active es t
  bound : 3 * m + 4 ≤ 2 * es.length

/-- The interior ranks are 1 through m. -/
def internal (m : Nat) : List Nat := (List.range m).map Nat.succ

/-- The coordinate map is inverse to the ranks on all relevant levels. -/
structure Encoding (r : Box) (bs : List Box) (d : Axis) (m : Nat)
    (rank coord : Nat → Nat) : Prop where
  left : rank (d.start r) = 0
  right : rank (d.stop r) = m + 1
  beginCoord : coord 0 = d.start r
  endCoord : coord (m + 1) = d.stop r
  strict : ∀ i j, i < j → j ≤ m + 1 → coord i < coord j
  inverse : ∀ i, i ≤ m + 1 → rank (coord i) = i
  start : ∀ b ∈ bs, coord (rank (d.start b)) = d.start b
  stop : ∀ b ∈ bs, coord (rank (d.stop b)) = d.stop b
  levels : Proposal.Levels r bs d ((internal m).map coord)

end Mondrian.Graph
