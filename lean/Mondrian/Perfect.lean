import Mondrian.Cover

namespace Mondrian

/-- All six permutations of a box's lengths are allowed. Position is irrelevant. -/
def Congruent (a b : Box) : Prop :=
  (a.dx = b.dx ∧ a.dy = b.dy ∧ a.dz = b.dz) ∨
  (a.dx = b.dx ∧ a.dy = b.dz ∧ a.dz = b.dy) ∨
  (a.dx = b.dy ∧ a.dy = b.dx ∧ a.dz = b.dz) ∨
  (a.dx = b.dy ∧ a.dy = b.dz ∧ a.dz = b.dx) ∨
  (a.dx = b.dz ∧ a.dy = b.dx ∧ a.dz = b.dy) ∨
  (a.dx = b.dz ∧ a.dy = b.dy ∧ a.dz = b.dx)

instance (a b : Box) : Decidable (Congruent a b) := by
  unfold Congruent
  infer_instance

/-- Perfect integer Mondrian dissection in the unit-cell model. -/
structure Perfect (L : Nat) (bs : List Box) : Prop where
  positive : 0 < L
  nontrivial : 2 ≤ bs.length
  inside : ∀ b ∈ bs, Inside L b
  apart : bs.Pairwise Apart
  equalVolume : ∀ b ∈ bs, bs.length * volume b = L * L * L
  distinct : bs.Pairwise (fun a b => ¬ Congruent a b)
  covers : Covers L bs

/-- A small decidable certificate. The proof of coverage is derived. -/
theorem of_checks {L : Nat} {bs : List Box}
    (p : 0 < L) (n : 2 ≤ bs.length)
    (i : ∀ b ∈ bs, Inside L b)
    (a : bs.Pairwise Apart)
    (v : ∀ b ∈ bs, bs.length * volume b = L * L * L)
    (d : bs.Pairwise (fun u w => ¬ Congruent u w))
    (t : (bs.map volume).sum = L * L * L) : Perfect L bs :=
  ⟨p, n, i, a, v, d, cover_of_volume i a t⟩

/-- A cut must coincide with a lower endpoint. Look at a cell on the
diagonal with all three coordinates equal to the proposed cut level. -/
theorem noCut_of_starts {L : Nat} {bs : List Box} (p : Perfect L bs)
    (x : ∀ b ∈ bs, b.x = 0 ∨ ∃ c ∈ bs, c.x < b.x ∧ b.x < c.x + c.dx)
    (y : ∀ b ∈ bs, b.y = 0 ∨ ∃ c ∈ bs, c.y < b.y ∧ b.y < c.y + c.dy)
    (z : ∀ b ∈ bs, b.z = 0 ∨ ∃ c ∈ bs, c.z < b.z ∧ b.z < c.z + c.dz) :
    NoCut L bs := by
  intro t ht hL
  obtain ⟨b, hb, ⟨bx, ex, by', ey, bz, ez⟩, _⟩ := p.covers t t t hL hL hL
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_or_lt_of_le bx with e | l
    · subst t
      exact (x b hb).resolve_left (Nat.ne_of_gt ht)
    · exact ⟨b, hb, l, ex⟩
  · rcases Nat.eq_or_lt_of_le by' with e | l
    · subst t
      exact (y b hb).resolve_left (Nat.ne_of_gt ht)
    · exact ⟨b, hb, l, ey⟩
  · rcases Nat.eq_or_lt_of_le bz with e | l
    · subst t
      exact (z b hb).resolve_left (Nat.ne_of_gt ht)
    · exact ⟨b, hb, l, ez⟩

end Mondrian
