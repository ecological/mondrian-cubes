import Mondrian.Balance
import Mondrian.Divisors

/-! The factorial grid for arbitrary positive integer rectangular hosts.
The floor test at modulus q detects the intervals whose widths are multiples
of q. The remaining terms vanish after clearing denominators modulo qV. -/

namespace Mondrian
namespace Grid

private def cost (d : Axis) (q : Nat) (b : Box) : Nat :=
  d.area b * (d.stop b / q - d.start b / q)

private theorem telescoping (d : Axis) (q : Nat) (bs : List Box) :
    (bs.map (fun b => d.area b * (d.stop b / q))).sum =
    (bs.map (fun b => d.area b * (d.start b / q))).sum + (bs.map (cost d q)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have step : d.area b * (d.stop b / q) = d.area b * (d.start b / q) + cost d q b := by
      unfold cost
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.div_le_div_right
        (show d.start b ≤ d.stop b from Nat.le_add_right _ _))]
    simp only [List.map_cons, List.sum_cons, ih, step]
    omega

private theorem summed {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (q : Nat) : (bs.map (cost d q)).sum = cost d q r := by
  have e := h.moment d (fun t => t / q)
  rw [telescoping] at e
  have one := telescoping d q [r]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at one
  omega

private theorem hit_cost (d : Axis) (q : Nat) (hq : 0 < q) (b : Box)
    (hit : q ∣ d.width b) : q * cost d q b = volume b := by
  obtain ⟨k, e⟩ := hit
  unfold cost
  rw [d.volume_eq, Axis.stop, e, Nat.add_mul_div_left _ _ hq, Nat.add_sub_cancel_left]
  ac_rfl

private theorem miss_cost (d : Axis) (q K : Nat) (b : Box)
    (div : d.width b ∣ K) : q * volume b ∣ K * (q * cost d q b) := by
  obtain ⟨u, hu⟩ := div
  refine ⟨u * (d.stop b / q - d.start b / q),?_⟩
  unfold cost
  rw [d.volume_eq, hu]
  ac_rfl

private theorem tally (d : Axis) (q K V : Nat) (hq : 0 < q) (bs : List Box)
    (vol : ∀ b ∈ bs, volume b = V)
    (div : ∀ b ∈ bs, ¬ q ∣ d.width b → d.width b ∣ K) :
    ∃ m, K * (q * (bs.map (cost d q)).sum) =
      V * (K * hits q (bs.map d.width)) + q * V * m := by
  induction bs with
  | nil => exact ⟨0,by simp [hits]⟩
  | cons b bs ih =>
    have vb := vol b (by simp)
    obtain ⟨m,hm⟩ := ih (fun c hc => vol _ (List.mem_cons_of_mem _ hc))
      (fun c hc => div _ (List.mem_cons_of_mem _ hc))
    have inc : hits q ((b :: bs).map d.width) =
        hits q (bs.map d.width) + if q ∣ d.width b then 1 else 0 := by
      simp only [hits, List.map_cons, List.countP_cons, decide_eq_true_eq]
    rw [inc, List.map_cons, List.sum_cons, Nat.mul_add q, Nat.mul_add K, hm]
    by_cases hi : q ∣ d.width b
    · refine ⟨m,?_⟩
      rw [if_pos hi, hit_cost d q hq b hi, vb, Nat.mul_add K, Nat.mul_one, Nat.mul_add V,
          Nat.mul_comm K V]
      omega
    · have t := miss_cost d q K b (div _ (by simp) hi)
      rw [vb] at t
      obtain ⟨u, hu⟩ := t
      refine ⟨m+u,?_⟩
      rw [if_neg hi, Nat.add_zero, hu, Nat.mul_add (q * V)]
      omega

private theorem cancel {g C k q : Nat} (hq : 0 < q) (dg : g ∣ q)
    (cop : Nat.Coprime (q / g) C) (h : q ∣ g * C * k) : q ∣ g * k := by
  have e := Nat.mul_div_cancel' dg
  have gp := Nat.pos_of_dvd_of_pos dg hq
  rw [Nat.mul_assoc] at h
  have t : g * (q / g) ∣ g * (C * k) := by rwa [e]
  have u := cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left gp t)
  exact e ▸ Nat.mul_dvd_mul_left g u

open Grid in
theorem layout_gap {r : Box} {bs : List Box} (h : Layout r bs) (d : Axis) :
    GapLaw (d.width r) (bs.map d.width) := by
  intro q g hq dg mx
  obtain ⟨C,cop,mul⟩ := multiplier hq dg (d.width r :: bs.map d.width) mx
  have n := h.nontrivial
  obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (by omega : 0 < bs.length)
  have vi := h.volume_identity b hb
  have vp : 0 < volume b := by
    rw [d.volume_eq]
    exact Nat.mul_pos (d.width_pos (h.inside b hb).1) (d.area_pos (h.inside b hb).1)
  let K := g * C
  have clear : ∀ c ∈ bs, ¬ q ∣ d.width c → d.width c ∣ K := by
    intro c hc
    exact mul _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hc,rfl⟩))
  obtain ⟨m,hm⟩ := tally d q K (volume b) hq bs (fun c hc => h.equalVolume c hc b hb) clear
  rw [summed h] at hm
  rw [List.length_map]
  apply cancel hq dg cop
  change q ∣ K * _
  apply Nat.dvd_of_mul_dvd_mul_left vp
  by_cases high : q ∣ d.width r
  · rw [if_pos high, Nat.mul_sub, Nat.mul_sub]
    rw [hit_cost _ _ hq _ high, ← vi,
      show K * (bs.length * volume b) = volume b * (K * bs.length) from by ac_rfl] at hm
    rw [hm, Nat.add_sub_cancel_left, Nat.mul_comm q (volume b)]
    exact Nat.dvd_mul_right _ _
  · rw [if_neg high]
    have low := miss_cost d q K r (mul _ (by simp) high)
    rw [← vi, show q * (bs.length * volume b) = volume b * q * bs.length from by ac_rfl,
        hm] at low
    have t := Nat.dvd_trans (Nat.dvd_mul_right _ _) low
    rw [Nat.mul_comm q (volume b)] at t
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr t

end Grid

/-- The reduced numerator and denominator of any length divided by its
host length divide the factorial of the piece count, in cross-product form. -/
theorem Layout.factorial_grid {r : Box} {bs : List Box} (h : Layout r bs)
    (d : Axis) (b : Box) (hb : b ∈ bs) :
    d.width r ∣ Grid.fact bs.length * d.width b ∧
    d.width b ∣ Grid.fact bs.length * d.width r := by
  have t := Grid.grid (Grid.layout_gap h d) (d.width_pos h.positive)
    (d.width_pos (h.inside b hb).1) (List.mem_map.mpr ⟨_,hb,rfl⟩)
  rwa [List.length_map] at t

end Mondrian
