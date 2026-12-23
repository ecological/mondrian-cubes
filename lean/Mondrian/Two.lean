import Mondrian.Host

/-! Two boxes in a rectangular host must be slabs with the same transverse
dimensions. Equal volume forces the third length to agree too. -/

namespace Mondrian

private theorem slabs {r a b : Box} (ha : InHost r a) (hb : InHost r b)
    (hp : Positive r) (sep : Apart a b) (fills : Fills r [a, b]) :
    (a.dy = b.dy ∧ a.dz = b.dz) ∨ (a.dx = b.dx ∧ a.dz = b.dz) ∨
    (a.dx = b.dx ∧ a.dy = b.dy) := by
  have cell : ∀ i j k, Contains r i j k → Contains a i j k ∨ Contains b i j k := by
    intro i j k h
    obtain ⟨c, hc, hc'⟩ := fills i j k h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inl hc'
    · exact .inr hc'
  unfold InHost Positive at ha hb
  unfold Positive at hp
  unfold Contains at cell
  -- In the separating direction, take a section through the start of each slab.
  -- The first and last transverse cells in each section determine both lengths.
  by_cases hx : a.x + a.dx ≤ b.x ∨ b.x + b.dx ≤ a.x
  · left
    have la := cell a.x r.y r.z (by omega)
    have lb := cell b.x r.y r.z (by omega)
    have ua := cell a.x (r.y + r.dy - 1) (r.z + r.dz - 1) (by omega)
    have ub := cell b.x (r.y + r.dy - 1) (r.z + r.dz - 1) (by omega)
    omega
  by_cases hy : a.y + a.dy ≤ b.y ∨ b.y + b.dy ≤ a.y
  · right; left
    have la := cell r.x a.y r.z (by omega)
    have lb := cell r.x b.y r.z (by omega)
    have ua := cell (r.x + r.dx - 1) a.y (r.z + r.dz - 1) (by omega)
    have ub := cell (r.x + r.dx - 1) b.y (r.z + r.dz - 1) (by omega)
    omega
  right; right
  have hz : a.z + a.dz ≤ b.z ∨ b.z + b.dz ≤ a.z := by unfold Apart at sep; omega
  have la := cell r.x r.y a.z (by omega)
  have lb := cell r.x r.y b.z (by omega)
  have ua := cell (r.x + r.dx - 1) (r.y + r.dy - 1) a.z (by omega)
  have ub := cell (r.x + r.dx - 1) (r.y + r.dy - 1) b.z (by omega)
  omega

theorem three_le_of_layout {r : Box} {bs : List Box} (h : Layout r bs) :
    3 ≤ bs.length := by
  have hn := h.nontrivial
  match bs with
  | [] | [_] => simp at hn
  | _ :: _ :: _ :: _ => simp
  | [a, b] =>
    have ha := h.inside a (by simp)
    have hb := h.inside b (by simp)
    have he := h.equalVolume a (by simp) b (by simp)
    unfold volume at he
    exfalso
    apply List.pairwise_pair.mp h.distinct
    obtain ⟨px, py, pz⟩ := hb.1
    rcases slabs ha hb h.positive (List.pairwise_pair.mp h.apart) h.covers with
      ⟨ey, ez⟩ | ⟨ex, ez⟩ | ⟨ex, ey⟩
    · rw [ey, ez] at he
      exact ⟨Nat.mul_right_cancel py (Nat.mul_right_cancel pz he), ey, ez⟩
    · rw [ex, ez] at he
      exact ⟨ex, Nat.mul_left_cancel px (Nat.mul_right_cancel pz he), ez⟩
    · rw [ex, ey] at he
      exact ⟨ex, ey, Nat.mul_left_cancel (Nat.mul_pos px py) he⟩

end Mondrian
