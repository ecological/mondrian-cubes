import Mondrian.Perfect

/-! The weaker problem needed for the minimum argument.  A rectangular
host may have any lower corner. Only repeated ordered dimensions are forbidden. -/
namespace Mondrian

def Positive (b : Box) : Prop := 0 < b.dx ∧ 0 < b.dy ∧ 0 < b.dz

def InHost (r b : Box) : Prop :=
  Positive b ∧ r.x ≤ b.x ∧ b.x + b.dx ≤ r.x + r.dx ∧
  r.y ≤ b.y ∧ b.y + b.dy ≤ r.y + r.dy ∧
  r.z ≤ b.z ∧ b.z + b.dz ≤ r.z + r.dz

def Fills (r : Box) (bs : List Box) : Prop :=
  ∀ i j k, Contains r i j k → ∃ b ∈ bs, Contains b i j k

structure Layout (r : Box) (bs : List Box) : Prop where
  positive : Positive r
  nontrivial : 2 ≤ bs.length
  inside : ∀ b ∈ bs, InHost r b
  apart : bs.Pairwise Apart
  equalVolume : ∀ b ∈ bs, ∀ c ∈ bs, volume b = volume c
  distinct : bs.Pairwise (fun a b => ¬ (a.dx = b.dx ∧ a.dy = b.dy ∧ a.dz = b.dz))
  covers : Fills r bs

def Uncut (r : Box) (bs : List Box) : Prop :=
  (∀ t, r.x < t → t < r.x + r.dx → ∃ b ∈ bs, b.x < t ∧ t < b.x + b.dx) ∧
  (∀ t, r.y < t → t < r.y + r.dy → ∃ b ∈ bs, b.y < t ∧ t < b.y + b.dy) ∧
  (∀ t, r.z < t → t < r.z + r.dz → ∃ b ∈ bs, b.z < t ∧ t < b.z + b.dz)

end Mondrian

namespace Mondrian

def cube (L : Nat) : Box := ⟨0, 0, 0, L, L, L⟩

theorem Perfect.layout {L : Nat} {bs : List Box} (p : Perfect L bs) :
    Layout (cube L) bs := by
  refine ⟨⟨p.positive, p.positive, p.positive⟩, p.nontrivial, ?_, p.apart, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := p.inside b hb
    simp only [InHost, cube, Nat.zero_add]
    exact ⟨⟨h1,h2,h3⟩, Nat.zero_le _, h4, Nat.zero_le _, h5, Nat.zero_le _, h6⟩
  · intro b hb c hc
    have hn := p.nontrivial
    exact Nat.mul_left_cancel (by omega : 0 < bs.length)
      ((p.equalVolume _ hb).trans (p.equalVolume _ hc).symm)
  · exact p.distinct.imp (fun h eq => h (.inl eq))
  · intro i j k hp
    simp only [Contains, cube, Nat.zero_add] at hp
    obtain ⟨b,hb,hit,_⟩ := p.covers i j k hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2
    exact ⟨b,hb,hit⟩

theorem Layout.restrict {r s : Box} {bs xs : List Box} (h : Layout r bs)
    (sub : xs.Sublist bs) (pos : Positive s) (hn : 2 ≤ xs.length)
    (hin : ∀ b ∈ xs, InHost s b) (hc : Fills s xs) : Layout s xs :=
  ⟨pos, hn, hin, h.apart.sublist sub,
   fun b hb c hc' => h.equalVolume b (sub.subset hb) c (sub.subset hc'),
   h.distinct.sublist sub, hc⟩

theorem Fills.nonempty {s : Box} {xs : List Box} (hc : Fills s xs)
    (hs : Positive s) : 0 < xs.length := by
  obtain ⟨b, hb, _⟩ := hc s.x s.y s.z (by unfold Contains; unfold Positive at hs; omega)
  exact List.length_pos_of_mem hb

end Mondrian
