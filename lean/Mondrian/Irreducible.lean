import Mondrian.Data

/-! No nontrivial proper group of pieces in the four uncut layouts forms a box.
For a pair of pieces, take their bounding box. Every piece meeting it in a unit
cell is forced into any rectangular group containing the pair. Repeat with the
larger bounding box. Three passes through the lists suffice for these layouts.
-/

namespace Mondrian

/-- A rectangular subfamily with two distinct members contains every piece. -/
def Irreducible (bs : List Box) : Prop :=
  ∀ group : List Box, group ⊆ bs →
    (∃ a ∈ group, ∃ b ∈ group, a ≠ b) →
    (∃ r : Box, ∀ i j k, Contains r i j k ↔ ∃ b ∈ group, Contains b i j k) →
    bs ⊆ group

namespace Closure

def Hull (a b : Box) : Box :=
  ⟨min a.x b.x, min a.y b.y, min a.z b.z,
   max (a.x + a.dx) (b.x + b.dx) - min a.x b.x,
   max (a.y + a.dy) (b.y + b.dy) - min a.y b.y,
   max (a.z + a.dz) (b.z + b.dz) - min a.z b.z⟩

def Meet (a b : Box) : Prop :=
  max a.x b.x < min (a.x + a.dx) (b.x + b.dx) ∧
  max a.y b.y < min (a.y + a.dy) (b.y + b.dy) ∧
  max a.z b.z < min (a.z + a.dz) (b.z + b.dz)

instance (a b : Box) : Decidable (Meet a b) := by unfold Meet; infer_instance

def sweep (bs : List Box) (h : Box) : Box :=
  bs.foldl (fun q c => if Meet q c then Hull q c else q) h

def forced (bs : List Box) (a b : Box) : Prop :=
  ∀ c ∈ bs, Meet (sweep bs (sweep bs (sweep bs (Hull a b)))) c

instance (bs : List Box) (a b : Box) : Decidable (forced bs a b) := by
  unfold forced
  infer_instance

private def Within (b r : Box) : Prop :=
  r.x ≤ b.x ∧ b.x + b.dx ≤ r.x + r.dx ∧
  r.y ≤ b.y ∧ b.y + b.dy ≤ r.y + r.dy ∧
  r.z ≤ b.z ∧ b.z + b.dz ≤ r.z + r.dz

private theorem encloses {L : Nat} {b r : Box} (inside : Inside L b)
    (covers : ∀ i j k, Contains b i j k → Contains r i j k) : Within b r := by
  unfold Inside at inside
  have lo := covers b.x b.y b.z (by unfold Contains; omega)
  have hi := covers (b.x + b.dx - 1) (b.y + b.dy - 1) (b.z + b.dz - 1)
    (by unfold Contains; omega)
  unfold Contains at lo hi
  unfold Within
  omega

private theorem within_hull {a b r : Box} (ha : Within a r) (hb : Within b r) :
    Within (Hull a b) r := by
  unfold Within at *
  simp only [Hull]
  omega

private theorem either_way {R : Box → Box → Prop} {bs : List Box}
    (h : bs.Pairwise R) {a b : Box} (ha : a ∈ bs) (hb : b ∈ bs) (ne : a ≠ b) :
    R a b ∨ R b a := by
  induction bs with
  | nil => simp at ha
  | cons c bs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | hta <;>
      rcases List.mem_cons.mp hb with rfl | htb
    · exact (ne rfl).elim
    · exact .inl (head _ htb)
    · exact .inr (head _ hta)
    · exact ih tail hta htb

private theorem within_sweep {r : Box} (bs : List Box) (h : Box) (start : Within h r)
    (step : ∀ c ∈ bs, ∀ q, Within q r → Meet q c → Within c r) :
    Within (sweep bs h) r := by
  induction bs generalizing h with
  | nil => exact start
  | cons b bs ih =>
    unfold sweep
    rw [List.foldl_cons]
    apply ih
    · split
      · exact within_hull start (step b (by simp) h start (by assumption))
      · exact start
    · intro c hc
      exact step c (List.mem_cons.mpr (.inr hc))

/-- It suffices to check one orientation of each pair and three scans per pair.
The number of scans affects sufficiency only. The test is sound whenever it succeeds. -/
theorem irreducible_of_forced {L : Nat} {bs : List Box}
    (inside : ∀ b ∈ bs, Inside L b) (apart : bs.Pairwise Apart)
    (pairs : bs.Pairwise (forced bs)) : Irreducible bs := by
  rintro group sub ⟨a, ha, b, hb, ne⟩ ⟨r, hr⟩
  have within : ∀ t ∈ group, Within t r := by
    intro t ht
    apply encloses (inside t (sub ht))
    exact fun i j k hc => (hr i j k).mpr ⟨t, ht, hc⟩
  have forced_mem : ∀ c ∈ bs, ∀ q, Within q r → Meet q c → c ∈ group := by
    intro c hc q hq hm
    unfold Meet at hm
    unfold Within at hq
    have inside_r : Contains r (max q.x c.x) (max q.y c.y) (max q.z c.z) := by
      unfold Contains
      omega
    obtain ⟨d, hd, cell⟩ := (hr _ _ _).mp inside_r
    by_cases he : c = d
    · exact he ▸ hd
    · have hsep := either_way apart hc (sub hd) he
      unfold Contains at cell
      unfold Apart at hsep
      omega
  have advance : ∀ q, Within q r → Within (sweep bs q) r := by
    intro q hq
    exact within_sweep bs q hq (fun c hc p hp m => within c (forced_mem c hc p hp m))
  intro c hc
  rcases either_way pairs (sub ha) (sub hb) ne with ab | ba
  · exact forced_mem c hc _
      (advance _ (advance _ (advance _ (within_hull (within a ha) (within b hb))))) (ab c hc)
  · exact forced_mem c hc _
      (advance _ (advance _ (advance _ (within_hull (within b hb) (within a ha))))) (ba c hc)

end Closure

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem class_14_1_irreducible : Irreducible class_14_1 := by
  apply Closure.irreducible_of_forced (L := 2520)
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem class_14_2_irreducible : Irreducible class_14_2 := by
  apply Closure.irreducible_of_forced (L := 5040)
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem class_15_1_irreducible : Irreducible class_15_1 := by
  apply Closure.irreducible_of_forced (L := 360)
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem class_15_2_irreducible : Irreducible class_15_2 := by
  apply Closure.irreducible_of_forced (L := 540)
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Mondrian
