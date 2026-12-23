import Mondrian.Perfect

/-! Uniform dilation of a perfect dissection by a positive integer. -/
namespace Mondrian

def scaleBox (k : Nat) (b : Box) : Box :=
  ⟨k * b.x, k * b.y, k * b.z, k * b.dx, k * b.dy, k * b.dz⟩

theorem volume_scaleBox (k : Nat) (b : Box) :
    volume (scaleBox k b) = k * k * k * volume b := by
  unfold volume scaleBox
  dsimp
  ac_rfl

private theorem total_of_equal {v : Nat} {bs : List Box} (hn : 2 ≤ bs.length)
    (heq : ∀ b ∈ bs, bs.length * volume b = v) : (bs.map volume).sum = v := by
  have tsum : ∀ (ts : List Box), (∀ b ∈ ts, bs.length * volume b = v) →
      bs.length * (ts.map volume).sum = ts.length * v := by
    intro ts
    induction ts with
    | nil => simp
    | cons b ts ih =>
      intro h
      obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp h
      rw [List.map_cons, List.sum_cons, Nat.mul_add, hb, ih ht, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  exact Nat.mul_left_cancel (by omega : 0 < bs.length) (tsum bs heq)

/-- Every positive integral dilation tiles its new cube perfectly. -/
theorem scale_perfect {L k : Nat} {bs : List Box} (p : Perfect L bs) (hk : 0 < k) :
    Perfect (k * L) (bs.map (scaleBox k)) := by
  have hn : 2 ≤ (bs.map (scaleBox k)).length := by
    simpa only [List.length_map] using p.nontrivial
  have hi : ∀ b ∈ bs.map (scaleBox k), Inside (k * L) b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hx, hy, hz, ex, ey, ez⟩ := p.inside a ha
    simp only [Inside, scaleBox, ← Nat.mul_add, Nat.mul_le_mul_left_iff hk]
    exact ⟨Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ex, ey, ez⟩
  have hp : (bs.map (scaleBox k)).Pairwise Apart := by
    rw [List.pairwise_map]
    refine p.apart.imp ?_
    intro a b h
    simpa only [Apart, scaleBox, ← Nat.mul_add, Nat.mul_le_mul_left_iff hk] using h
  have he : ∀ b ∈ bs.map (scaleBox k),
      (bs.map (scaleBox k)).length * volume b = k * L * (k * L) * (k * L) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    rw [List.length_map, volume_scaleBox, Nat.mul_left_comm, p.equalVolume a ha]
    ac_rfl
  have hd : (bs.map (scaleBox k)).Pairwise (fun a b => ¬ Congruent a b) := by
    rw [List.pairwise_map]
    refine p.distinct.imp ?_
    intro a b h
    simpa only [Congruent, scaleBox, Nat.mul_right_inj (Nat.ne_of_gt hk)] using h
  exact ⟨Nat.mul_pos hk p.positive, hn, hi, hp, he, hd,
    cover_of_volume hi hp (total_of_equal hn he)⟩

end Mondrian
