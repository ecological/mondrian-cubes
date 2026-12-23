import Std

/-! A divisibility argument requiring no factorization library. A positive
integer is tested using divisors whose own divisors form a chain. -/
namespace Mondrian.Grid

def Chain (q : Nat) : Prop :=
  ∀ u v : Nat, u ∣ q → v ∣ q → u ∣ v ∨ v ∣ u

theorem Chain.down {q g : Nat} (h : Chain q) (d : g ∣ q) : Chain g :=
  fun u v a b => h u v (Nat.dvd_trans a d) (Nat.dvd_trans b d)

/-- If the divisor lattice is not a chain, write its top as the lcm of
two strictly smaller divisors. This avoids having to choose a prime. -/
theorem by_chain {m a : Nat} (hm : 0 < m)
    (test : ∀ q, q ∣ m → Chain q → q ∣ a) : m ∣ a := by
  by_cases h : Chain m
  · exact test m (Nat.dvd_refl _) h
  unfold Chain at h
  simp only [Classical.not_forall, not_or] at h
  obtain ⟨u,v,hu,hv,hn,hp⟩ := h
  have dl := Nat.lcm_dvd hu hv
  obtain ⟨k, hk⟩ := dl
  have hu' := Nat.dvd_lcm_left u v
  have hv' := Nat.dvd_lcm_right u v
  have hl : 0 < u.lcm v := Nat.lcm_pos (Nat.pos_of_dvd_of_pos hu hm)
    (Nat.pos_of_dvd_of_pos hv hm)
  have ku : u * k ∣ m := hk.symm ▸ Nat.mul_dvd_mul_right hu' k
  have kv : v * k ∣ m := hk.symm ▸ Nat.mul_dvd_mul_right hv' k
  have kp : 0 < k := by by_cases z : k = 0 <;> simp_all
  have su : u < u.lcm v := Nat.lt_of_le_of_ne (Nat.le_of_dvd hl hu')
    (fun e => hp (e.symm ▸ hv'))
  have sv : v < u.lcm v := Nat.lt_of_le_of_ne (Nat.le_of_dvd hl hv')
    (fun e => hn (e.symm ▸ hu'))
  have lu : u*k < m := hk.symm ▸ Nat.mul_lt_mul_of_pos_right su kp
  have lv : v*k < m := hk.symm ▸ Nat.mul_lt_mul_of_pos_right sv kp
  have iu := by_chain (Nat.mul_pos (Nat.pos_of_dvd_of_pos hu hm) kp)
    (fun q d => test q (Nat.dvd_trans d ku))
  have iv := by_chain (Nat.mul_pos (Nat.pos_of_dvd_of_pos hv hm) kp)
    (fun q d => test q (Nat.dvd_trans d kv))
  have both := Nat.lcm_dvd iu iv
  rwa [Nat.lcm_mul_right, ← hk] at both
termination_by m

/-- The largest gcd strictly below q among a nonempty set of exceptions. -/
theorem previous {q : Nat} (hq : 0 < q) (ch : Chain q) (ws : List Nat)
    (miss : ∃ w ∈ ws, ¬ q ∣ w) :
    ∃ g, g ∣ q ∧ g < q ∧ (∃ w ∈ ws, ¬ q ∣ w ∧ g ∣ w) ∧
      ∀ w ∈ ws, ¬ q ∣ w → q.gcd w ∣ g := by
  induction ws with
  | nil => simp at miss
  | cons w ws ih =>
    have split : ¬ q ∣ w ∨ ∃ v ∈ ws, ¬ q ∣ v := by
      obtain ⟨x,hx,bad⟩ := miss
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inl bad
      · exact .inr ⟨_,hm,bad⟩
    have d := Nat.gcd_dvd_left q w
    have dw := Nat.gcd_dvd_right q w
    have lt (bad : ¬ q ∣ w) : q.gcd w < q :=
      Nat.lt_of_le_of_ne (Nat.le_of_dvd hq d) (fun e => bad (e ▸ dw))
    by_cases ex : ∃ v ∈ ws, ¬ q ∣ v
    · obtain ⟨g,dg,lg,⟨v,hv,bv,gv⟩,m⟩ := ih ex
      by_cases ok : ¬ q ∣ w ∧ ¬ q.gcd w ∣ g
      · have gd := (ch _ _ d dg).resolve_left ok.2
        refine ⟨_,d,lt ok.1,⟨w,by simp,ok.1,dw⟩,?_⟩
        intro t ht bt
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.dvd_refl _
        · exact Nat.dvd_trans (m t ht bt) gd
      · refine ⟨_,dg,lg,⟨v,by simp [hv],bv,gv⟩,?_⟩
        intro t ht bt
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Classical.byContradiction fun hh => ok ⟨bt,hh⟩
        · exact m _ ht bt
    · have bw := split.resolve_right ex
      refine ⟨_, d, lt bw, ⟨w,by simp,bw,dw⟩,?_⟩
      intro t ht bt
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Nat.dvd_refl _
      · exact False.elim (ex ⟨t,ht,bt⟩)


private theorem shrink {u v w : Nat} (h : Nat.Coprime u v) (d : w ∣ u) :
    Nat.Coprime w v := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left w v) d) (Nat.gcd_dvd_right w v)

theorem multiplier {q g : Nat} (hq : 0 < q) (dg : g ∣ q)
    (ws : List Nat) (mx : ∀ w ∈ ws, ¬ q ∣ w → q.gcd w ∣ g) :
    ∃ C, Nat.Coprime (q / g) C ∧ ∀ w ∈ ws, ¬ q ∣ w → w ∣ g * C := by
  induction ws with
  | nil => exact ⟨1, Nat.coprime_one_right _, by simp⟩
  | cons w ws ih =>
    obtain ⟨C,hC,div⟩ := ih (fun v hv => mx v (List.mem_cons_of_mem _ hv))
    by_cases hw : q ∣ w
    · refine ⟨C,hC,?_⟩
      intro v hv hn
      rcases List.mem_cons.mp hv with rfl | hv
      · contradiction
      · exact div v hv hn
    have d := mx w (by simp) hw
    have small : q / g ∣ q / q.gcd w := by
      apply (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mpr
      have m := Nat.mul_dvd_mul_right d (q/g)
      rwa [Nat.mul_div_cancel' dg] at m
    have cop := shrink (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left w hq)) small
    refine ⟨C * (w / q.gcd w), hC.mul_right cop, ?_⟩
    intro v hv hn
    rcases List.mem_cons.mp hv with hv | hv
    · subst v
      have u := Nat.mul_dvd_mul_right d (w / q.gcd w)
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right q w)] at u
      rw [Nat.mul_left_comm g C _]
      exact Nat.dvd_mul_left_of_dvd u _
    · rw [← Nat.mul_assoc]
      exact Nat.dvd_mul_right_of_dvd (div v hv hn) _

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_dvd {i j : Nat} (h : i ≤ j) : fact i ∣ fact j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; exact Nat.dvd_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e]; exact Nat.dvd_refl _
    · rw [fact]
      exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

def hits (q : Nat) (ws : List Nat) := ws.countP (fun w => decide (q ∣ w))

theorem hits_le (q : Nat) (ws : List Nat) : hits q ws ≤ ws.length :=
  List.countP_le_length

theorem hits_pos {q w : Nat} {ws : List Nat} (hw : w ∈ ws) (dq : q ∣ w) :
    0 < hits q ws := List.countP_pos_iff.mpr ⟨w,hw,by simpa⟩

theorem more {q g : Nat} {ws : List Nat} (d : g ∣ q)
    (e : ∃ w ∈ ws, ¬ q ∣ w ∧ g ∣ w) : hits q ws < hits g ws := by
  induction ws with
  | nil => simp at e
  | cons x xs ih =>
    have weak : hits q xs ≤ hits g xs := by
      apply List.countP_mono_left
      intro v _ hv
      simp only [decide_eq_true_eq] at *
      exact Nat.dvd_trans d hv
    obtain ⟨w,hw,hq,hg⟩ := e
    have s (i : Nat) : hits i (x :: xs) = hits i xs + if i ∣ x then 1 else 0 := by
      simp only [hits, List.countP_cons, decide_eq_true_eq]
    rw [s,s]
    rcases List.mem_cons.mp hw with eq | hm
    · subst w
      simp [hq,hg]
      omega
    · have h := ih ⟨w,hm,hq,hg⟩
      by_cases u : q ∣ x
      · simp [u, Nat.dvd_trans d u, h]
      · rw [if_neg u]
        omega

/-- The modulus q is a chain divisor. The gap to the previous gcd g is
paid for by the number of widths on the side away from the host width. -/
def GapLaw (H : Nat) (ws : List Nat) : Prop :=
  ∀ q g, 0 < q → g ∣ q →
    (∀ w ∈ H :: ws, ¬ q ∣ w → q.gcd w ∣ g) →
    q ∣ g * (if q ∣ H then ws.length - hits q ws else hits q ws)

private theorem below {H w : Nat} {ws : List Nat} (gap : GapLaw H ws)
    (hw : w ∈ ws) (q : Nat) (p : 0 < q) (ch : Chain q) (high : q ∣ H) :
    q ∣ fact (ws.length - hits q ws) * w := by
  by_cases done : q ∣ w
  · exact Nat.dvd_mul_left_of_dvd done _
  obtain ⟨g,d,lt,⟨u,hu,qu,gu⟩,mx⟩ :=
    previous p ch (H::ws) ⟨w,List.mem_cons_of_mem _ hw,done⟩
  have mem : u ∈ ws := (List.mem_cons.mp hu).resolve_left (by rintro rfl; contradiction)
  have inc := more d ⟨u,mem,qu,gu⟩
  have lim := hits_le g ws
  have pay := gap q g p d mx
  rw [if_pos high, Nat.mul_comm] at pay
  have ih := below gap hw g (Nat.pos_of_dvd_of_pos d p) (ch.down d) (Nat.dvd_trans d high)
  have aux : ws.length - hits g ws ≤ ws.length - hits q ws - 1 := by omega
  have t := Nat.dvd_trans ih (Nat.mul_dvd_mul_right (fact_dvd aux) w)
  apply Nat.dvd_trans pay
  have kpos : 0 < ws.length - hits q ws := by omega
  generalize ws.length - hits q ws = k at t kpos ⊢
  cases k with
  | zero => omega
  | succ k =>
    rw [fact, Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ t
termination_by q

private theorem above {H w : Nat} {ws : List Nat} (gap : GapLaw H ws)
    (hw : w ∈ ws) (q : Nat) (p : 0 < q) (ch : Chain q) (high : q ∣ w) :
    q * fact (hits q ws - 1) ∣ H * fact ws.length := by
  have lim := hits_le q ws
  have pos := hits_pos hw high
  by_cases done : q ∣ H
  · exact Nat.mul_dvd_mul done (fact_dvd (by omega))
  obtain ⟨g,d,lt,⟨u,hu,qu,gu⟩,mx⟩ := previous p ch (H::ws) ⟨H,by simp,done⟩
  have pay := gap q g p d mx
  rw [if_neg done] at pay
  have s : g * fact (hits q ws) ∣ H * fact ws.length := by
    by_cases last : g ∣ H
    · exact Nat.mul_dvd_mul last (fact_dvd lim)
    have mem : u ∈ ws := (List.mem_cons.mp hu).resolve_left (by rintro rfl; contradiction)
    have inc := more d ⟨u,mem,qu,gu⟩
    have ih := above gap hw g (Nat.pos_of_dvd_of_pos d p) (ch.down d) (Nat.dvd_trans d high)
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left g (fact_dvd (by omega))) ih
  apply Nat.dvd_trans (Nat.mul_dvd_mul_right pay _)
  rw [Nat.mul_assoc]
  have e : hits q ws * fact (hits q ws - 1) = fact (hits q ws) := by
    generalize hits q ws = k at pos ⊢
    cases k with
    | zero => omega
    | succ k => rfl
  rwa [e]
termination_by q

theorem grid {H w : Nat} {ws : List Nat} (gap : GapLaw H ws)
    (hH : 0 < H) (hw : 0 < w) (mem : w ∈ ws) :
    H ∣ fact ws.length * w ∧ w ∣ fact ws.length * H := by
  constructor
  · apply by_chain hH
    intro q d ch
    exact Nat.dvd_trans (below gap mem q (Nat.pos_of_dvd_of_pos d hH) ch d)
      (Nat.mul_dvd_mul_right (fact_dvd (Nat.sub_le _ _)) w)
  · rw [Nat.mul_comm]
    apply by_chain hw
    intro q d ch
    exact Nat.dvd_trans (Nat.dvd_mul_right q _)
      (above gap mem q (Nat.pos_of_dvd_of_pos d hw) ch d)

end Mondrian.Grid
