import Mondrian.Host

/-! Project a layout onto one axis. Each box gives a weighted interval.
Its weight is the number of unit cells in a transverse face. -/
namespace Mondrian

inductive Axis where
  | x | y | z
  deriving DecidableEq, Repr

namespace Axis

def start (d : Axis) (b : Box) : Nat :=
  match d with
  | x => b.x
  | y => b.y
  | z => b.z

def width (d : Axis) (b : Box) : Nat :=
  match d with
  | x => b.dx
  | y => b.dy
  | z => b.dz

def stop (d : Axis) (b : Box) : Nat := d.start b + d.width b

def active (d : Axis) (t : Nat) (b : Box) : Prop := d.start b ≤ t ∧ t < d.stop b

instance (d : Axis) (t : Nat) (b : Box) : Decidable (d.active t b) := by
  unfold active
  infer_instance

def next : Axis → Axis
  | x => y
  | y => z
  | z => x

def prev : Axis → Axis
  | x => z
  | y => x
  | z => y

def area (d : Axis) (b : Box) : Nat := d.next.width b * d.prev.width b

theorem width_pos {b : Box} (d : Axis) (h : Positive b) : 0 < d.width b := by
  cases d <;> simp only [width] <;> unfold Positive at h <;> omega

theorem area_pos {b : Box} (d : Axis) (h : Positive b) : 0 < d.area b :=
  Nat.mul_pos (d.next.width_pos h) (d.prev.width_pos h)

theorem bounds {r b : Box} (d : Axis) (h : InHost r b) :
    d.start r ≤ d.start b ∧ d.stop b ≤ d.stop r := by
  cases d <;> simp only [start, stop, width] <;> unfold InHost at h <;> omega

theorem volume_eq (d : Axis) (b : Box) : volume b = d.width b * d.area b := by
  cases d <;> simp only [volume, area, next, prev, width] <;> ac_rfl

/-- Coordinates in a transverse rectangle. -/
private def face (d : Axis) (b : Box) : List (Nat × Nat) :=
  (List.range' (d.next.start b) (d.next.width b)).flatMap fun i =>
    (List.range' (d.prev.start b) (d.prev.width b)).map fun j => (i,j)

private theorem face_length (d : Axis) (b : Box) : (face d b).length = d.area b := by
  simp only [face, List.length_flatMap, List.length_map, List.length_range',
    List.map_const', List.sum_replicate_nat, area]

private theorem face_nodup (d : Axis) (b : Box) : (face d b).Nodup := by
  unfold face List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    refine (List.nodup_range' (s := d.prev.start b) (n := d.prev.width b)).imp ?_
    intro u v h e
    exact h (congrArg Prod.snd e)
  · refine (List.nodup_range' (s := d.next.start b) (n := d.next.width b)).imp ?_
    intro u v h p hp q hq eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact h (congrArg Prod.fst eq)

private theorem face_mem (d : Axis) (b : Box) (i j : Nat) :
    (i,j) ∈ face d b ↔ d.next.active i b ∧ d.prev.active j b := by
  simp only [face, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_range'_1,
    active, stop]
  constructor
  · rintro ⟨_, h, _, h', rfl, rfl⟩
    exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩
    exact ⟨i,h,j,h',rfl,rfl⟩

private theorem same_place {d : Axis} {a b : Box} {t : Nat} {p : Nat × Nat}
    (sep : Apart a b) (ha : d.active t a) (hb : d.active t b)
    (pa : p ∈ face d a) (pb : p ∈ face d b) : False := by
  obtain ⟨i,j⟩ := p
  rw [face_mem] at pa pb
  unfold Apart at sep
  cases d <;> simp only [active, start, stop, next, prev, width] at ha hb pa pb <;> omega

private theorem subset_face {r b : Box} {d : Axis} (h : InHost r b) :
    face d b ⊆ face d r := by
  rintro ⟨i,j⟩ hp
  have a := d.next.bounds h
  have c := d.prev.bounds h
  rw [face_mem] at hp ⊢
  unfold active at *
  omega

private theorem fill_face {r : Box} {bs : List Box} {d : Axis} {t : Nat}
    (h : Fills r bs) (ht : d.active t r) (i j : Nat)
    (hp : (i,j) ∈ face d r) : ∃ b ∈ bs, d.active t b ∧ (i,j) ∈ face d b := by
  simp only [face_mem] at hp ⊢
  cases d
  · obtain ⟨b,hb,c⟩ := h t i j ⟨ht.1,ht.2,hp.1.1,hp.1.2,hp.2⟩
    exact ⟨b,hb,⟨c.1,c.2.1⟩,⟨c.2.2.1,c.2.2.2.1⟩,c.2.2.2.2⟩
  · obtain ⟨b,hb,c⟩ := h j t i ⟨hp.2.1,hp.2.2,ht.1,ht.2,hp.1⟩
    exact ⟨b,hb,⟨c.2.2.1,c.2.2.2.1⟩,c.2.2.2.2,⟨c.1,c.2.1⟩⟩
  · obtain ⟨b,hb,c⟩ := h i j t ⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2,ht⟩
    exact ⟨b,hb,c.2.2.2.2,⟨c.1,c.2.1⟩,⟨c.2.2.1,c.2.2.2.1⟩⟩

private theorem len_mono {α : Type} [DecidableEq α] {xs ys : List α}
    (h : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self ..)
    have len := List.length_erase_of_mem hx
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    have he : xs ⊆ ys.erase x := fun a ha =>
      (List.mem_erase_of_ne (show a ≠ x by rintro rfl; contradiction)).mpr
        (sub (List.mem_cons_of_mem _ ha))
    have := ih hd he
    have := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

end Axis
open Axis

/-- Every unit slab has the full cross-sectional area of the host. -/
theorem Layout.slice_area {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (t : Nat) (ht : d.active t r) :
    ((bs.filter (fun b => decide (d.active t b))).map d.area).sum = d.area r := by
  let selected := bs.filter (fun b => decide (d.active t b))
  have mem (b : Box) : b ∈ selected ↔ b ∈ bs ∧ d.active t b := by
    simp only [selected, List.mem_filter, decide_eq_true_eq]
  have nd : (selected.flatMap (face d)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun b _ => face_nodup d b, ?_⟩
    have sep : selected.Pairwise Apart := h.apart.filter _
    refine (List.pairwise_iff_getElem.mpr ?_)
    intro i j hi hj lt p hp q hq eq
    have a := ((mem _).mp (List.getElem_mem hi)).2
    have b := ((mem _).mp (List.getElem_mem hj)).2
    exact same_place (List.pairwise_iff_getElem.mp sep i j hi hj lt) a b hp (eq.symm ▸ hq)
  have sub : selected.flatMap (face d) ⊆ face d r := by
    intro p hp
    obtain ⟨b,hb,hp'⟩ := List.mem_flatMap.mp hp
    exact subset_face (h.inside b ((mem _).mp hb).1) hp'
  have sup : face d r ⊆ selected.flatMap (face d) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨b,hb,c,q⟩ := fill_face h.covers ht i j hp
    exact List.mem_flatMap.mpr ⟨b,(mem b).mpr ⟨hb,c⟩,q⟩
  have eq := Nat.le_antisymm (len_mono nd sub) (len_mono (face_nodup d r) sup)
  simp only [List.length_flatMap, face_length] at eq
  exact eq

/- Telescope weighted first differences of a test function. Both sides are
kept nonnegative so the argument requires no ordered-ring machinery. -/
private theorem slab_step (d : Axis) (t : Nat) (f : Nat → Nat) (b : Box) :
    d.area b * f (min (t+1) (d.stop b)) + d.area b * f (min t (d.start b)) +
        (if d.active t b then d.area b else 0) * f t =
    d.area b * f (min (t+1) (d.start b)) + d.area b * f (min t (d.stop b)) +
        (if d.active t b then d.area b else 0) * f (t+1) := by
  have hw : d.start b ≤ d.stop b := Nat.le_add_right _ _
  by_cases ha : d.active t b
  · have ⟨hs,he⟩ := ha
    rw [if_pos ha, Nat.min_eq_left he, Nat.min_eq_right hs, Nat.min_eq_right (by omega :
      d.start b ≤ t + 1), Nat.min_eq_left (by omega : t ≤ d.stop b)]
    simp only [Nat.succ_eq_add_one]; omega
  rw [if_neg ha]
  unfold active at ha
  by_cases hs : t < d.start b
  · rw [Nat.min_eq_left (by omega : t+1 ≤ d.stop b), Nat.min_eq_left (Nat.le_of_lt hs),
        Nat.min_eq_left hs, Nat.min_eq_left (by omega : t ≤ d.stop b)]
    simp
  · rw [Nat.min_eq_right (by omega : d.stop b ≤ t+1), Nat.min_eq_right (by omega : d.start b ≤ t),
        Nat.min_eq_right (by omega : d.start b ≤ t+1), Nat.min_eq_right (by omega : d.stop b ≤ t)]
    simp [Nat.add_comm]

private def clipped (d : Axis) (bs : List Box) (e : Box → Nat) (t : Nat)
    (f : Nat → Nat) : Nat := (bs.map (fun b => d.area b * f (min t (e b)))).sum

private theorem sum_slab_step (d : Axis) (t : Nat) (f : Nat → Nat) (bs : List Box) :
    clipped d bs d.stop (t+1) f + clipped d bs d.start t f +
        ((bs.filter (fun b => decide (d.active t b))).map d.area).sum * f t =
    clipped d bs d.start (t+1) f + clipped d bs d.stop t f +
        ((bs.filter (fun b => decide (d.active t b))).map d.area).sum * f (t+1) := by
  induction bs with
  | nil => simp [clipped]
  | cons b bs ih =>
    have v := slab_step d t f b
    unfold clipped at *
    simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq]
    by_cases h : d.active t b
    · simp only [if_pos h, List.map_cons, List.sum_cons, Nat.add_mul] at v ⊢
      omega
    · simp only [if_neg h, Nat.zero_mul] at v ⊢
      omega

private theorem cumulative {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (f : Nat → Nat) (t : Nat) :
    clipped d bs d.stop t f + d.area r * f (min t (d.start r)) =
    clipped d bs d.start t f + d.area r * f (min t (d.stop r)) := by
  induction t with
  | zero => simp [clipped]
  | succ t ih =>
    have area : ((bs.filter (fun b => decide (d.active t b))).map d.area).sum =
        if d.active t r then d.area r else 0 := by
      by_cases a : d.active t r
      · rw [if_pos a, h.slice_area d t a]
      · have nf : bs.filter (fun b => decide (d.active t b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have bound := d.bounds (h.inside b hb)
          simp only [decide_eq_true_eq]
          unfold active at *
          omega
        simp [nf, a]
    have sum := sum_slab_step d t f bs
    rw [area] at sum
    have delta := slab_step d t f r
    omega

/-- The weighted endpoint identity, for any test function of the level. -/
theorem Layout.moment {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (f : Nat → Nat) :
    (bs.map (fun b => d.area b * f (d.stop b))).sum + d.area r * f (d.start r) =
    (bs.map (fun b => d.area b * f (d.start b))).sum + d.area r * f (d.stop r) := by
  have unclip (e : Box → Nat) (he : ∀ b ∈ bs, e b ≤ d.stop r) :
      clipped d bs e (d.stop r) f = (bs.map (fun b => d.area b * f (e b))).sum := by
    unfold clipped
    congr 1
    apply List.map_congr_left
    intro b hb
    rw [Nat.min_eq_right (he b hb)]
  have c := cumulative h d f (d.stop r)
  rw [unclip d.stop (fun b hb => (d.bounds (h.inside b hb)).2),
      unclip d.start (fun b hb => Nat.le_trans (Nat.le_add_right _ _) (d.bounds (h.inside b hb)).2),
      Nat.min_eq_right (show d.start r ≤ d.stop r from Nat.le_add_right _ _),
      Nat.min_self] at c
  exact c

private theorem volume_from_ends (d : Axis) (bs : List Box) :
    (bs.map (fun b => d.area b * d.stop b)).sum =
    (bs.map (fun b => d.area b * d.start b)).sum + (bs.map volume).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [stop, Nat.mul_add, Nat.mul_comm (d.area b) (d.width b), ← d.volume_eq b]
    omega

/-- The identity test function gives the total volume. -/
theorem Layout.total_volume {r : Box} {bs : List Box} (h : Layout r bs) :
    (bs.map volume).sum = volume r := by
  have m := h.moment .x (fun t => t)
  rw [volume_from_ends, show Axis.x.stop r = Axis.x.start r + Axis.x.width r from rfl,
      Nat.mul_add, Nat.mul_comm (Axis.x.area r) (Axis.x.width r), ← Axis.x.volume_eq r] at m
  omega

theorem Layout.volume_identity {r : Box} {bs : List Box} (h : Layout r bs)
    (b : Box) (hb : b ∈ bs) : bs.length * volume b = volume r := by
  have e := h.total_volume
  rw [List.map_congr_left (fun c hc => h.equalVolume c hc b hb),
    List.map_const', List.sum_replicate_nat] at e
  exact e

private theorem endpoint_mass (d : Axis) (bs : List Box) (e : Box → Nat) (t : Nat) :
    (bs.map (fun b => d.area b * (if e b = t then 1 else 0))).sum =
    ((bs.filter (fun b => decide (e b = t))).map d.area).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    by_cases he : e b = t <;> simp [ih, he]

/-- At each internal level the areas entering and leaving are equal. -/
theorem Layout.balance {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (t : Nat) (lo : d.start r < t) (hi : t < d.stop r) :
    ((bs.filter (fun b => decide (d.stop b = t))).map d.area).sum =
    ((bs.filter (fun b => decide (d.start b = t))).map d.area).sum := by
  have m := h.moment d (fun u => if u = t then 1 else 0)
  simpa only [endpoint_mass, if_neg (Nat.ne_of_lt lo), if_neg (Nat.ne_of_gt hi),
    Nat.mul_zero, Nat.add_zero] using m

/-- The reciprocal weights are exact integer quotients of the common volume. -/
theorem Layout.reciprocal_balance {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (t : Nat) (lo : d.start r < t) (hi : t < d.stop r)
    (a : Box) (ha : a ∈ bs) :
    ((bs.filter (fun b => decide (d.stop b = t))).map
      (fun b => volume a / d.width b)).sum =
    ((bs.filter (fun b => decide (d.start b = t))).map
      (fun b => volume a / d.width b)).sum := by
  have eq (p : Box → Bool) :
      (bs.filter p).map (fun b => volume a / d.width b) = (bs.filter p).map d.area := by
    apply List.map_congr_left
    intro b hb
    have hmem := (List.mem_filter.mp hb).1
    rw [h.equalVolume a ha b hmem, d.volume_eq b, Nat.mul_div_cancel_left _
      (d.width_pos (h.inside b hmem).1)]
  rw [eq, eq, h.balance d t lo hi]

private theorem swap_sections {r : Box} {bs : List Box} (h : Layout r bs)
    {d : Axis} {i j : Nat} {a b : Box} (ha : a ∈ bs)
    (ai : d.active i a) (aj : ¬ d.active j a) (rj : d.active j r)
    (sole : ∀ c ∈ bs, d.active j c → ¬ d.active i c → c = b) :
    face d a ⊆ face d b := by
  rintro ⟨u,v⟩ p
  obtain ⟨c,hc,cj,pc⟩ := fill_face h.covers rj u v (subset_face (h.inside a ha) p)
  have ne : c ≠ a := by rintro rfl; exact aj cj
  have sep : ∀ z ∈ bs.erase a, Apart a z :=
    (List.pairwise_cons.mp (h.apart.perm (List.perm_cons_erase ha)
      (by intro u v h; unfold Apart at *; omega))).1
  have ci : ¬ d.active i c :=
    fun q => same_place (sep _ ((List.mem_erase_of_ne ne).mpr hc)) ai q p pc
  exact (sole c hc cj ci) ▸ pc

private theorem face_dim {a b : Box} {d : Axis} (p : Positive a)
    (sub : face d a ⊆ face d b) :
    d.next.width a ≤ d.next.width b ∧ d.prev.width a ≤ d.prev.width b := by
  have hn := d.next.width_pos p
  have hp := d.prev.width_pos p
  have hits (u v : Nat) (h : d.next.active u a ∧ d.prev.active v a) :
      d.next.active u b ∧ d.prev.active v b :=
    (face_mem d b _ _).mp (sub ((face_mem d a _ _).mpr h))
  have l := hits (d.next.start a) (d.prev.start a) (by unfold active stop; omega)
  have u := hits (d.next.stop a - 1) (d.prev.stop a - 1) (by unfold active stop; omega)
  unfold active stop at l u
  omega

/-- An interior level cannot have just one interval ending and one starting.
Their transverse rectangles would agree and equal volume would then
force identical ordered triples. -/
theorem Layout.no_single_transition {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (t : Nat) (a b : Box) (ha : a ∈ bs) (hb : b ∈ bs)
    (ea : d.stop a = t) (sb : d.start b = t)
    (soleEnd : ∀ c ∈ bs, d.stop c = t → c = a)
    (soleStart : ∀ c ∈ bs, d.start c = t → c = b) : False := by
  have pa := (h.inside a ha).1
  have pb := (h.inside b hb).1
  have wa := d.width_pos pa
  have wb := d.width_pos pb
  have la := d.bounds (h.inside a ha)
  have lb := d.bounds (h.inside b hb)
  have left : d.active (t-1) a := by unfold active stop at *; omega
  have right : d.active t b := by unfold active stop at *; omega
  have ab : face d a ⊆ face d b := by
    apply swap_sections (j := t) h ha left (by unfold active; omega) (by unfold active stop at *; omega)
    intro c hc x y
    apply soleStart c hc
    unfold active at x y
    omega
  have ba : face d b ⊆ face d a := by
    apply swap_sections (j := t-1) h hb right (by unfold active stop at *; omega) (by unfold active stop at *; omega)
    intro c hc x y
    apply soleEnd c hc
    unfold active at x y
    omega
  have h1 := face_dim pa ab
  have h2 := face_dim pb ba
  have en : d.next.width a = d.next.width b := Nat.le_antisymm h1.1 h2.1
  have ep : d.prev.width a = d.prev.width b := Nat.le_antisymm h1.2 h2.2
  have vol := h.equalVolume a ha b hb
  rw [d.volume_eq a,d.volume_eq b,area,area,en,ep] at vol
  have ew := Nat.mul_right_cancel (d.area_pos pb) vol
  have ne : b ≠ a := by rintro rfl; unfold stop at ea; omega
  have dim := List.pairwise_cons.mp (h.distinct.perm (List.perm_cons_erase ha)
    (by intro u v h eq; exact h ⟨eq.1.symm,eq.2.1.symm,eq.2.2.symm⟩))
  apply dim.1 b ((List.mem_erase_of_ne ne).mpr hb)
  cases d <;> simp only [next,prev,width] at en ep ew <;> omega

end Mondrian
