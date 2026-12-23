import Mondrian.Balance

/-! Integer certification of a proposed set of vertex coordinates.
A threshold on the coordinate error picks out a cut in the projection graph.
Across such a cut, every exact reciprocal discrepancy has the same sign
after orientation. This yields a bound without the number of internal levels. -/
namespace Mondrian
namespace Proposal

/-- Absolute difference of two natural numbers. -/
def gap (x y : Nat) : Nat := (x - y) + (y - x)

/-- Proposed width of an edge, measured in units of 1/S of the host. -/
def len (d : Axis) (u : Nat → Nat) (b : Box) := u (d.stop b) - u (d.start b)

/-- Floor of S times the reciprocal of a proposed normalized length. -/
def weight (d : Axis) (S : Nat) (u : Nat → Nat) (b : Box) : Nat :=
  S * S / len d u b

/-- The proposed interval is shorter than the true normalized interval.
The extra unit in the rounded weight compensates for taking a floor. -/
private theorem short (l D w S : Nat) (hd : l ≤ D) (hw : 0 < w) (hs : w ≤ S)
    (h : D * w ≤ S * l) :
    (S * l - D * w) * l + D * D * S ≤ (S*S/w + 1) * D * l := by
  have hwD : l * w ≤ D * S := Nat.mul_le_mul hd hs
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    _ = (S * l - D * w) * (l * w) + D * D * S * w := by
      rw [Nat.add_mul, Nat.mul_assoc (S*l-D*w) l w]
    _ ≤ (S * l - D * w) * (D * S) + D * D * S * w :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hwD) _
    _ = (S * l - D * w) * (D * S) + (D * w) * (D * S) := by
      congr 1; ac_rfl
    _ = (S * l) * (D * S) := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
    _ = S * S * (D * l) := by ac_rfl
    _ ≤ w * (S*S/w + 1) * (D * l) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_mul_div_succ _ hw))
    _ = _ := by ac_rfl

private theorem long (l D w S : Nat) (hd : l ≤ D) (hw : 0 < w) (hs : w ≤ S)
    (h : S * l ≤ D * w) :
    (D * w - S * l) * l + S*S/w * D * l ≤ D * D * S := by
  have hwD : l * w ≤ D * S := Nat.mul_le_mul hd hs
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    _ = (D*w-S*l) * (l*w) + S*S/w * w * (D*l) := by
      rw [Nat.add_mul]
      congr 1 <;> ac_rfl
    _ ≤ (D*w-S*l) * (D*S) + S*S * (D*l) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hwD) (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = (D*w-S*l) * (D*S) + S*l * (D*S) := by congr 1; ac_rfl
    _ = D*w * (D*S) := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
    _ = _ := by ac_rfl

/-- For each vertex x, compare its coordinate error S*x - D*u(x) to
the error at the chosen pivot p, using only unsigned arithmetic. -/
def cut (D S : Nat) (u : Nat → Nat) (p x : Nat) : Nat :=
  if S * p + D * u x < S * x + D * u p then 1 else 0

private theorem cut_bound (D S : Nat) (u : Nat → Nat) (p x : Nat) :
    cut D S u p x ≤ 1 := by unfold cut; split <;> omega

private theorem cut_boundary {d : Axis} {r : Box} {S : Nat} {u : Nat → Nat}
    (start : u (d.start r) = 0) (stop : u (d.stop r) = S) (p : Nat) :
    cut (d.width r) S u p (d.start r) = cut (d.width r) S u p (d.stop r) := by
  unfold cut
  rw [start,stop,Axis.stop,Nat.mul_add S (d.start r),Nat.mul_comm S (d.width r)]
  simp only [Nat.mul_zero]
  split <;> split <;> omega

private theorem cut_sign {d : Axis} {b : Box} {D S : Nat} {u : Nat → Nat} {p : Nat}
    (hw : 0 < len d u b) :
    (cut D S u p (d.start b) < cut D S u p (d.stop b) → D * len d u b ≤ S * d.width b) ∧
    (cut D S u p (d.stop b) < cut D S u p (d.start b) → S * d.width b ≤ D * len d u b) := by
  have eq : D * u (d.stop b) = D * u (d.start b) + D * len d u b := by
    rw [← Nat.mul_add]
    unfold len at *
    rw [Nat.add_sub_of_le (by omega)]
  have es : S * d.stop b = S * d.start b + S * d.width b := Nat.mul_add _ _ _
  unfold cut
  split <;> split <;> omega

private def loss (d : Axis) (D S : Nat) (u f : Nat → Nat) (b : Box) : Nat :=
  if f (d.start b) = f (d.stop b) then 0 else gap (S * d.width b) (D * len d u b)

private theorem edge (d : Axis) (D S V : Nat) (u : Nat → Nat) (p : Nat) (b : Box)
    (hd : d.width b ≤ D) (hw : 0 < len d u b) (hs : len d u b ≤ S)
    (hv : volume b = V) :
    let f := cut D S u p
    loss d D S u f b * V + weight d S u b * f (d.start b) * (D*V) +
      d.area b * f (d.stop b) * (D*D*S) ≤
    weight d S u b * f (d.stop b) * (D*V) + d.area b * f (d.start b) * (D*D*S) + D*V := by
  dsimp only
  have h₁ := cut_bound D S u p (d.start b)
  have h₂ := cut_bound D S u p (d.stop b)
  have ⟨pos,neg⟩ := cut_sign (p := p) (S := S) (D := D) hw
  rw [d.volume_eq b] at hv
  subst V
  unfold loss
  by_cases equal : cut D S u p (d.start b) = cut D S u p (d.stop b)
  · rw [if_pos equal,equal,Nat.zero_mul,Nat.zero_add]
    exact Nat.le_add_right _ _
  rw [if_neg equal]
  by_cases e : cut D S u p (d.start b) = 0
  · have e' : cut D S u p (d.stop b) = 1 := by omega
    have plus := pos (by omega)
    have h := Nat.mul_le_mul_right (d.area b) (short _ _ _ _ hd hw hs plus)
    simp only [e,e',gap,Nat.sub_eq_zero_of_le plus,Nat.add_zero,
      Nat.mul_zero,Nat.zero_mul,Nat.mul_one,weight]
    rw [Nat.add_mul (S*S/len d u b) 1 D, Nat.one_mul, Nat.add_mul, Nat.add_mul,
      Nat.add_mul] at h
    exact Nat.le_trans (Nat.le_of_eq (by congr 1 <;> ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by congr 1 <;> ac_rfl)))
  · have e' : cut D S u p (d.stop b) = 0 := by omega
    have e'' : cut D S u p (d.start b) = 1 := by omega
    have minus := neg (by omega)
    have h := Nat.mul_le_mul_right (d.area b) (long _ _ _ _ hd hw hs minus)
    simp only [e'',e',gap,Nat.sub_eq_zero_of_le minus,Nat.add_zero,Nat.zero_add,
      Nat.mul_zero,Nat.zero_mul,Nat.mul_one,weight]
    rw [Nat.add_mul] at h
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.le_of_eq (by congr 1 <;> ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

private theorem edges (d : Axis) (D S V : Nat) (u : Nat → Nat) (p : Nat) (bs : List Box)
    (hd : ∀ b ∈ bs, d.width b ≤ D) (hw : ∀ b ∈ bs, 0 < len d u b ∧ len d u b ≤ S)
    (hv : ∀ b ∈ bs, volume b = V) :
    let f := cut D S u p
    (bs.map (loss d D S u f)).sum * V +
      (bs.map (fun b => weight d S u b * f (d.start b))).sum * (D*V) +
      (bs.map (fun b => d.area b * f (d.stop b))).sum * (D*D*S) ≤
    (bs.map (fun b => weight d S u b * f (d.stop b))).sum * (D*V) +
      (bs.map (fun b => d.area b * f (d.start b))).sum * (D*D*S) + bs.length * (D*V) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨a,a'⟩ := List.forall_mem_cons.mp hd
    obtain ⟨⟨b1,b2⟩,b'⟩ := List.forall_mem_cons.mp hw
    obtain ⟨c,c'⟩ := List.forall_mem_cons.mp hv
    have e := edge d D S V u p b a b1 b2 c
    have s := ih a' b' c'
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul] at e s ⊢
    omega

private theorem mem_sum {bs : List Box} {a : Box} (ha : a ∈ bs) (g : Box → Nat) :
    g a ≤ (bs.map g).sum := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | m
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

/-- Every chosen cut separating the endpoints of an edge detects its error. -/
private theorem across {r : Box} {bs : List Box} (h : Layout r bs) (d : Axis)
    (S R : Nat) (u : Nat → Nat) (p : Nat)
    (sl : u (d.start r) = 0) (sr : u (d.stop r) = S)
    (hw : ∀ b ∈ bs, 0 < len d u b ∧ len d u b ≤ S)
    (resid : ∀ f : Nat → Nat, (∀ t, f t ≤ 1) → f (d.start r) = f (d.stop r) →
      (bs.map (fun b => weight d S u b * f (d.stop b))).sum ≤
      (bs.map (fun b => weight d S u b * f (d.start b))).sum + R)
    (a : Box) (ha : a ∈ bs)
    (sep : cut (d.width r) S u p (d.start a) ≠ cut (d.width r) S u p (d.stop a)) :
    gap (S * d.width a) (d.width r * len d u a) ≤ (R + bs.length) * d.width r := by
  let D := d.width r
  let V := volume a
  let f := cut D S u p
  have width_bound (b : Box) (hb : b ∈ bs) : d.width b ≤ D := by
    have bound := d.bounds (h.inside b hb)
    unfold Axis.stop at bound
    unfold D
    omega
  have vp : 0 < V := by
    obtain ⟨x,y,z⟩ := (h.inside a ha).1
    exact Nat.mul_pos (Nat.mul_pos x y) z
  have same : f (d.start r) = f (d.stop r) := cut_boundary sl sr p
  have moment := h.moment d f
  rw [same] at moment
  have eq := Nat.add_right_cancel moment
  have estimate := edges d D S V u p bs width_bound hw (fun b hb => h.equalVolume _ hb a ha)
  change (bs.map (loss d D S u f)).sum * V +
      (bs.map (fun b => weight d S u b * f (d.start b))).sum * (D*V) +
      (bs.map (fun b => d.area b * f (d.stop b))).sum * (D*D*S) ≤
    (bs.map (fun b => weight d S u b * f (d.stop b))).sum * (D*V) +
      (bs.map (fun b => d.area b * f (d.start b))).sum * (D*D*S) + bs.length * (D*V) at estimate
  rw [eq] at estimate
  have res := Nat.mul_le_mul_right (D*V) (resid f (cut_bound _ _ _ p) same)
  rw [Nat.add_mul] at res
  have k := mem_sum ha (loss d D S u f)
  apply Nat.le_trans _ (Nat.le_trans k _)
  · simp only [loss,f,D,if_neg sep,Nat.le_refl]
  · change _ ≤ (R + bs.length) * D
    apply Nat.le_of_mul_le_mul_right _ vp
    rw [Nat.mul_assoc (R + bs.length), Nat.add_mul]
    omega

/-- Rounded total incidence at a vertex for one orientation of the edges. -/
def mass (bs : List Box) (w e : Box → Nat) (x : Nat) : Nat :=
  (bs.map (fun b => if e b = x then w b else 0)).sum

private theorem singleton_sum (vs : List Nat) (nd : vs.Nodup) (f : Nat → Nat)
    (x w : Nat) (hx : x ∉ vs → f x = 0) :
    (vs.map (fun t => (if x = t then w else 0) * f t)).sum = w * f x := by
  induction vs with
  | nil => simp [hx (by simp)]
  | cons t ts ih =>
    obtain ⟨nh,nt⟩ := List.nodup_cons.mp nd
    by_cases e : x = t
    · subst x
      have key : ts.map (fun a => (if t = a then w else 0) * f a) = ts.map (fun _ => 0) := by
        apply List.map_congr_left
        intro a ha
        have hne : t ≠ a := by rintro rfl; contradiction
        simp [hne]
      rw [List.map_cons, List.sum_cons, key]
      simp [List.map_const', List.sum_replicate_nat]
    · simp only [List.map_cons, List.sum_cons, if_neg e, Nat.zero_mul, Nat.zero_add]
      exact ih nt (by intro h; exact hx (by simp [e,h]))

private theorem sum_add (vs : List Nat) (f g : Nat → Nat) :
    (vs.map (fun t => (f t + g t))).sum = (vs.map f).sum + (vs.map g).sum := by
  induction vs with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem collect (bs : List Box) (w e : Box → Nat) (vs : List Nat) (nd : vs.Nodup)
    (f : Nat → Nat) (hx : ∀ b ∈ bs, e b ∉ vs → f (e b) = 0) :
    (bs.map (fun b => w b * f (e b))).sum =
    (vs.map (fun t => mass bs w e t * f t)).sum := by
  induction bs with
  | nil => simp [mass, List.map_const', List.sum_replicate_nat]
  | cons b bs ih =>
    obtain ⟨hh,ht⟩ := List.forall_mem_cons.mp hx
    rw [List.map_cons, List.sum_cons, ih ht]
    unfold mass
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [sum_add, singleton_sum vs nd f (e b) (w b) hh]

private theorem regroup_bound (bs : List Box) (w e s : Box → Nat) (vs : List Nat)
    (nd : vs.Nodup) (f : Nat → Nat) (hf : ∀ t, f t ≤ 1)
    (he : ∀ b ∈ bs, e b ∉ vs → f (e b) = 0)
    (hs : ∀ b ∈ bs, s b ∉ vs → f (s b) = 0) :
    gap (bs.map (fun b => w b * f (e b))).sum (bs.map (fun b => w b * f (s b))).sum ≤
    (vs.map (fun t => gap (mass bs w e t) (mass bs w s t))).sum := by
  rw [collect bs w e vs nd f he, collect bs w s vs nd f hs]
  clear nd he hs
  induction vs with
  | nil => simp [gap]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    have : f t = 0 ∨ f t = 1 := by have := hf t; omega
    unfold gap at ih ⊢
    rcases this with h|h <;> simp only [h,Nat.mul_zero,Nat.mul_one] <;> omega

private theorem complement (bs : List Box) (w e : Box → Nat) (f : Nat → Nat)
    (hf : ∀ t, f t ≤ 1) :
    (bs.map (fun b => w b * f (e b))).sum +
      (bs.map (fun b => w b * (1 - f (e b)))).sum = (bs.map w).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons]
    have h : f (e b) = 0 ∨ f (e b) = 1 := by have := hf (e b); omega
    rcases h with h|h <;> simp only [h,Nat.mul_zero,Nat.mul_one,Nat.sub_zero,Nat.sub_self] <;> omega

/-- A list of internal levels must include every nonboundary endpoint.
Adding unused levels is harmless. -/
def Levels (r : Box) (bs : List Box) (d : Axis) (vs : List Nat) : Prop :=
  vs.Nodup ∧ ∀ b ∈ bs,
    (d.start b ∈ vs ∨ d.start b = d.start r ∨ d.start b = d.stop r) ∧
    (d.stop b ∈ vs ∨ d.stop b = d.start r ∨ d.stop b = d.stop r)

/-- Sum of absolute internal balances computed with reciprocal floors. -/
def residual (bs : List Box) (d : Axis) (S : Nat) (u : Nat → Nat) (vs : List Nat) :=
  let w := weight d S u
  (vs.map (fun t => gap (mass bs w d.stop t) (mass bs w d.start t))).sum

private theorem bound {r : Box} {bs : List Box} {d : Axis} {vs : List Nat}
    (levels : Levels r bs d vs) (S : Nat) (u f : Nat → Nat) (hf : ∀ t, f t ≤ 1)
    (end_eq : f (d.start r) = f (d.stop r)) :
    (bs.map (fun b => weight d S u b * f (d.stop b))).sum ≤
    (bs.map (fun b => weight d S u b * f (d.start b))).sum + residual bs d S u vs := by
  have base (g : Nat → Nat) (hg : ∀ t, g t ≤ 1) (gs : g (d.start r) = 0)
      (ge : g (d.stop r) = 0) :
      gap (bs.map (fun b => weight d S u b * g (d.stop b))).sum
         (bs.map (fun b => weight d S u b * g (d.start b))).sum ≤
         residual bs d S u vs := by
    apply regroup_bound _ _ _ _ _ levels.1 g hg
    · intro b hb hnot
      rcases ((levels.2 b hb).2.resolve_left hnot) with h | h
      · exact h ▸ gs
      · exact h ▸ ge
    · intro b hb hnot
      rcases ((levels.2 b hb).1.resolve_left hnot) with h | h
      · exact h ▸ gs
      · exact h ▸ ge
  by_cases h0 : f (d.start r) = 0
  · have h := base f hf h0 (end_eq.symm.trans h0)
    unfold gap at h
    omega
  have h := base (fun t => 1-f t) (by intro t;omega) (by omega) (by omega)
  have e := complement bs (weight d S u) d.stop f hf
  have s := complement bs (weight d S u) d.start f hf
  unfold gap at h
  omega

/-- For an arbitrary positive proposal with the prescribed boundary values,
the error in every normalized length is at most (residual + number of boxes)/S.
Both sides are cross-multiplied to give an exact integer statement. -/
theorem certified {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (S : Nat) (u : Nat → Nat) (vs : List Nat) (levels : Levels r bs d vs)
    (sl : u (d.start r) = 0) (sr : u (d.stop r) = S)
    (hw : ∀ b ∈ bs, 0 < len d u b ∧ len d u b ≤ S)
    (a : Box) (ha : a ∈ bs) :
    gap (S * d.width a) (d.width r * len d u a) ≤
      (residual bs d S u vs + bs.length) * d.width r := by
  have eq : d.width r * u (d.stop a) = d.width r * u (d.start a) + d.width r * len d u a := by
    have pos := (hw a ha).1
    rw [← Nat.mul_add]
    unfold len at *
    rw [Nat.add_sub_of_le (by omega)]
  have es : S * d.stop a = S * d.start a + S * d.width a := Nat.mul_add _ _ _
  by_cases plus : d.width r * len d u a < S * d.width a
  · apply across h d S _ u (d.start a) sl sr hw (bound levels S u) a ha
    unfold cut
    split <;> split <;> omega
  by_cases minus : S * d.width a < d.width r * len d u a
  · apply across h d S _ u (d.stop a) sl sr hw (bound levels S u) a ha
    unfold cut
    split <;> split <;> omega
  unfold gap
  omega

/-- Transport the error bound to any exact integral normalization.
For the factorial grid, use `Layout.width_exact` as the last argument. -/
theorem grid_certified {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (S : Nat) (u : Nat → Nat) (vs : List Nat) (levels : Levels r bs d vs)
    (sl : u (d.start r) = 0) (sr : u (d.stop r) = S)
    (hw : ∀ b ∈ bs, 0 < len d u b ∧ len d u b ≤ S)
    (a : Box) (ha : a ∈ bs)
    {F k : Nat} (hk : F * d.width a = d.width r * k) :
    gap (S * k) (F * len d u a) ≤
      (residual bs d S u vs + bs.length) * F := by
  have e := Nat.mul_le_mul_right F (certified h d S u vs levels sl sr hw a ha)
  apply Nat.le_of_mul_le_mul_right _ (d.width_pos h.positive)
  have eq : S * d.width a * F = S * k * d.width r := by
    rw [Nat.mul_assoc, Nat.mul_comm (d.width a), hk]
    ac_rfl
  have eq' : d.width r * len d u a * F = F * len d u a * d.width r := by ac_rfl
  rw [Nat.mul_right_comm (residual bs d S u vs + bs.length) (d.width r) F] at e
  unfold gap at e ⊢
  rw [Nat.add_mul, Nat.sub_mul, Nat.sub_mul, eq, eq'] at e
  rw [Nat.add_mul, Nat.sub_mul, Nat.sub_mul]
  exact e

/-- A proposal whose certified interval is shorter than one grid unit
determines the exact integer numerator by rounding to the nearest integer. -/
theorem round_grid {S target radius k : Nat}
    (narrow : 2 * radius < S)
    (hk : gap (S * k) target ≤ radius) :
    (target + S / 2) / S = k := by
  unfold gap at hk
  rw [Nat.mul_comm S k] at hk
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

theorem unique_grid {S target radius k j : Nat}
    (narrow : 2 * radius < S)
    (hk : gap (S * k) target ≤ radius)
    (hj : gap (S * j) target ≤ radius) : k = j :=
  (round_grid narrow hk).symm.trans (round_grid narrow hj)

end Proposal
end Mondrian
