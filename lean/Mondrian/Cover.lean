import Mondrian.Basic

/-! A coverage theorem by counting unit cells. The cell lists occur only in
the proof. No certificate has to enumerate even one of the large grids. -/
namespace Mondrian

private def cells (b : Box) : List (Nat × Nat × Nat) :=
  (List.range' b.x b.dx).flatMap fun i =>
    (List.range' b.y b.dy).flatMap fun j =>
      (List.range' b.z b.dz).map fun k => (i, j, k)

private theorem cell_mem (b : Box) (i j k : Nat) :
    (i, j, k) ∈ cells b ↔ Contains b i j k := by
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq, Contains]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, _, ⟨h3, h4⟩, _, ⟨h5, h6⟩, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨i, ⟨h1, h2⟩, j, ⟨h3, h4⟩, k, ⟨h5, h6⟩, rfl, rfl, rfl⟩

private theorem cell_count (b : Box) : (cells b).length = volume b := by
  simp only [cells, List.length_flatMap, List.length_map, List.length_range',
    List.map_const', List.sum_replicate_nat, volume, Nat.mul_assoc]

private theorem cells_nodup (b : Box) : (cells b).Nodup := by
  unfold cells List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      refine (List.nodup_range' (s := b.z) (n := b.dz)).imp ?_
      intro u v hne eq
      exact hne (congrArg (fun p => p.2.2) eq)
    · refine (List.nodup_range' (s := b.y) (n := b.dy)).imp ?_
      intro j j' hne p hp q hq eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      exact hne (congrArg (fun p => p.2.1) eq)
  · refine (List.nodup_range' (s := b.x) (n := b.dx)).imp ?_
    intro i i' hne p hp q hq eq
    obtain ⟨_, _, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨_, _, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq'
    exact hne (congrArg Prod.fst eq)

private theorem cannot_share {a b : Box} {i j k : Nat}
    (h : Apart a b) (ha : Contains a i j k) (hb : Contains b i j k) : False := by
  unfold Apart at h
  unfold Contains at ha hb
  omega

private theorem packing_nodup {bs : List Box} (ha : bs.Pairwise Apart) :
    (bs.flatMap cells).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun b _ => cells_nodup b, ha.imp ?_⟩
  rintro b c h ⟨i, j, k⟩ hp q hq rfl
  exact cannot_share h ((cell_mem b i j k).mp hp) ((cell_mem c i j k).mp hq)

private theorem reverseMem {α : Type} [DecidableEq α] (xs ys : List α)
    (unique : xs.Nodup) (sub : ∀ p ∈ xs, p ∈ ys)
    (lengths : xs.length = ys.length) (p : α) (hp : p ∈ ys) : p ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    have h := List.length_pos_of_mem hp
    simp at lengths
    omega
  | cons a xs ih =>
    have h := sub a (by simp)
    have hlen := List.length_erase_of_mem h
    rw [List.length_cons] at lengths
    obtain ⟨han, uniq⟩ := List.nodup_cons.mp unique
    by_cases he : p = a
    · simp [he]
    · apply List.mem_cons.mpr
      right
      apply ih (ys.erase a) uniq _ (by omega) ((List.mem_erase_of_ne he).mpr hp)
      intro q hq
      have hne : q ≠ a := by
        intro he'
        subst q
        exact han hq
      exact (List.mem_erase_of_ne hne).mpr (sub q (by simp [hq]))

private theorem same_owner {bs : List Box} (apart : bs.Pairwise Apart)
    {a b : Box} (ha : a ∈ bs) (hb : b ∈ bs) {i j k : Nat}
    (hpa : Contains a i j k) (hpb : Contains b i j k) : a = b := by
  induction bs with
  | nil => simp at ha
  | cons c bs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp ha with rfl | hta <;>
      rcases List.mem_cons.mp hb with rfl | htb
    · rfl
    · exact (cannot_share (head b htb) hpa hpb).elim
    · exact (cannot_share (head a hta) hpb hpa).elim
    · exact ih tail hta htb

/-- A finite disjoint packing whose total volume is the cube volume covers
every unit cell of the cube exactly once. -/
theorem cover_of_volume {L : Nat} {bs : List Box} (inside : ∀ b ∈ bs, Inside L b)
    (apart : bs.Pairwise Apart) (total : (bs.map volume).sum = L * L * L) :
    Covers L bs := by
  let cube : Box := ⟨0, 0, 0, L, L, L⟩
  have sub : ∀ p ∈ bs.flatMap cells, p ∈ cells cube := by
    rintro ⟨i, j, k⟩ hp
    obtain ⟨b, hb, hcell⟩ := List.mem_flatMap.mp hp
    have hin := inside b hb
    have h := (cell_mem b i j k).mp hcell
    apply (cell_mem cube i j k).mpr
    unfold Inside at hin
    unfold Contains at h
    simp only [Contains, cube, Nat.zero_add]
    omega
  have lengths : (bs.flatMap cells).length = (cells cube).length := by
    rw [List.length_flatMap, List.map_congr_left (fun b _ => cell_count b), total, cell_count]
    rfl
  intro i j k hi hj hk
  have hp : (i, j, k) ∈ cells cube := by
    rw [cell_mem]
    simp [cube, Contains, hi, hj, hk]
  have h := reverseMem _ _ (packing_nodup apart) sub lengths _ hp
  obtain ⟨b, hb, hcell⟩ := List.mem_flatMap.mp h
  have hpb := (cell_mem b i j k).mp hcell
  exact ⟨b, hb, hpb, fun _ hc hpc => same_owner apart hc hb hpc hpb⟩

end Mondrian
