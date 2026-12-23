import Mondrian.Filter
/-! Exhaust projections by sweeping across the host, one new level at a time.
Open intervals with the same start are interchangeable. For each start, only
the number ending at this level matters. The terminal level closes every
remaining interval. No choice of vertex count or reversal is needed. -/
namespace Mondrian.Graph
abbrev Test := Nat → List Edge → Bool

def splits : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | x :: xs =>
    let rest := xs.filter (fun a => a != x)
    let k := xs.length + 1 - rest.length
    (splits rest).flatMap fun (a,b) =>
      (List.range (k+1)).map fun t =>
        (List.replicate t x ++ a, List.replicate (k-t) x ++ b)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_unattach]
  exact Nat.lt_succ_of_le (by simpa using List.length_filter_le (fun a => a.val != x) xs.attach)

def close (i : Nat) (xs : List Nat) : List Edge := xs.map fun a => (a,i)

def cleanCheck (m : Nat) (es : List Edge) : Bool :=
  (internal m).all (fun t => !(banned (endsAt es t) (bornAt es t)))

def finish (test : Test) (i : Nat) (live : List Nat) (old : List Edge) : Bool :=
  let es := close i live ++ old
  !cleanCheck (i-1) es || test (i-1) es

def sweep (test : Test) (i left : Nat) (live : List Nat) (old : List Edge) : Nat → Bool
  | 0 => (left == 0) && finish test i live old
  | fuel+1 =>
    if left == 0 then finish test i live old
    else
      (splits live).all fun (killed,keep) =>
        killed.isEmpty || keep.isEmpty ||
        (List.range left).all fun a =>
          let k := a+1
          (k + killed.length < 3) ||
          sweep test (i+1) (left-k) (List.replicate k i ++ keep)
            (close i killed ++ old) fuel

def branch (test : Test) (n k : Nat) :=
  sweep test 1 (n-k) (List.replicate k 0) [] (n-k)

def enumerate (test : Test) (n : Nat) :=
  (List.range (n-1)).all fun a => branch test n (a+2)


private theorem isolate (x : Nat) (xs : List Nat) :
    (List.replicate (xs.filter (· == x)).length x ++ xs.filter (· != x)).Perm xs := by
  have h : (xs.filter (· == x)).map (fun _ => x) = xs.filter (· == x) := by
    suffices (xs.filter (· == x)).map (fun _ => x) = (xs.filter (· == x)).map id by simpa using this
    apply List.map_congr_left
    exact fun y hy => (eq_of_beq (List.mem_filter.mp hy).2).symm
  rw [List.map_const'] at h
  rw [h]
  exact List.filter_append_perm (· == x) xs

theorem split_all (xs a b : List Nat) (p : (a ++ b).Perm xs) :
    ∃ z ∈ splits xs, a.Perm z.1 ∧ b.Perm z.2 := by
  match xs with
  | [] =>
    have e := p.length_eq
    simp at e
    simp [splits,e.1,e.2]
  | x :: xs =>
    let left := a.filter (· != x)
    let right := b.filter (· != x)
    let rest := xs.filter (· != x)
    have l := isolate x a
    have r := isolate x b
    have q : (left ++ right).Perm rest := by
      have pp := p.filter (· != x)
      simpa [left,right,rest] using pp
    have smaller : rest.length < (x::xs).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨⟨c,d⟩,mem,u,v⟩ := split_all rest left right q
    let t := (a.filter (· == x)).length
    let j := (b.filter (· == x)).length
    have e : t+j = xs.length + 1 - rest.length := by
      have ha : t + left.length = a.length := by simpa [t,left] using l.length_eq
      have hb : j + right.length = b.length := by simpa [j,right] using r.length_eq
      have h := p.length_eq
      have h' := q.length_eq
      rw [List.length_append,List.length_cons] at h
      rw [List.length_append] at h'
      omega
    refine ⟨(List.replicate t x ++ c, List.replicate j x ++ d), ?_,
      l.symm.trans ((List.Perm.refl _).append u), r.symm.trans ((List.Perm.refl _).append v)⟩
    rw [splits]
    apply List.mem_flatMap.mpr
    refine ⟨(c,d),mem,List.mem_map.mpr ⟨t,List.mem_range.mpr ?_,?_⟩⟩
    · change t < xs.length + 1 - rest.length + 1
      omega
    · change (_, List.replicate (xs.length + 1 - rest.length - t) x ++ d) = _
      rw [← e,Nat.add_sub_cancel_left]
termination_by xs.length


private theorem uni_eq {xs ys : List Nat} (p : xs.Perm ys) :
    uniform xs = uniform ys := by
  have f (a b : List Nat) (q : a.Perm b) (h : uniform a = true) : uniform b = true := by
    unfold uniform at *
    apply List.all_eq_true.mpr
    intro x hx
    have eq (t : Nat) (ht : t ∈ b) : t = a.headD 0 :=
      eq_of_beq (List.all_eq_true.mp h t (q.mem_iff.mpr ht))
    cases b with
    | nil => contradiction
    | cons y ys =>
      exact beq_iff_eq.mpr ((eq x hx).trans (eq y (by simp)).symm)
  exact Bool.eq_iff_iff.mpr ⟨f _ _ p, f _ _ p.symm⟩

private theorem checked_clean {m : Nat} {es ys : List Edge} (c : Clean m es) (p : es.Perm ys) :
    cleanCheck m ys = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  have h := c (a+1) (Nat.succ_pos _) (List.mem_range.mp ha)
  have e : (endsAt es (a+1)).Perm (endsAt ys (a+1)) := (p.filter _).map _
  have b : (bornAt es (a+1)).Perm (bornAt ys (a+1)) := (p.filter _).map _
  unfold banned at h
  rw [e.length_eq,b.length_eq,uni_eq e,uni_eq b] at h
  simp only [banned, h, Bool.not_false]

private theorem partition {es : List Edge} (a b c : Edge → Bool)
    (f : ∀ e ∈ es, (a e = true ↔ c e = true ∧ b e = false)) :
    (es.filter a ++ es.filter (fun e => c e && b e)).Perm (es.filter c) := by
  have q := List.filter_append_perm (fun e => !b e) (es.filter c)
  rw [List.filter_filter,List.filter_filter] at q
  simp only [Bool.not_not] at q
  have eq : es.filter a = es.filter (fun e => c e && !b e) :=
    List.filter_congr fun e he => Bool.eq_iff_iff.mpr (by simp [f e he])
  rw [eq]
  simpa only [Bool.and_comm] using q

private def past (es : List Edge) (i : Nat) := es.filter (fun e => decide (e.2 < i))
private def wait (es : List Edge) (i : Nat) := es.filter (fun e => decide (i ≤ e.1))
private def liveAt (es : List Edge) (i : Nat) :=
  (es.filter (fun e => decide (e.1 < i ∧ i ≤ e.2))).map Prod.fst
private def through (es : List Edge) (i : Nat) :=
  (es.filter (fun e => decide (e.1 < i ∧ i < e.2))).map Prod.fst


private theorem separate {es : List Edge} (a b c : Edge → Bool)
    (f : ∀ e ∈ es, (a e = true ↔ c e = true ∧ b e = false) ∧ (b e = true → c e = true)) :
    (es.filter a ++ es.filter b).Perm (es.filter c) := by
  have hp := partition a b c (es := es) (fun e he => (f e he).1)
  have eq : es.filter (fun e => c e && b e) = es.filter b :=
    List.filter_congr fun e he => Bool.eq_iff_iff.mpr
      (by simp only [Bool.and_eq_true]; exact ⟨And.right, fun u => ⟨(f e he).2 u,u⟩⟩)
  rw [eq] at hp
  exact hp

variable {es : List Edge} {m : Nat}

private theorem split_live (v : Valid m es) (i : Nat) :
    (endsAt es i ++ through es i).Perm (liveAt es i) := by
  unfold endsAt through liveAt
  rw [← List.map_append]
  apply List.Perm.map
  apply separate
  intro e he
  have := v.ordered e he
  simp only [beq_iff_eq,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private theorem join_live (v : Valid m es) (i : Nat) :
    (List.replicate (outgoing es i) i ++ through es i).Perm (liveAt es (i+1)) := by
  let bs := es.filter (fun e => decide (e.1 = i))
  have r : bs.map Prod.fst = List.replicate (outgoing es i) i := by
    have q : bs.map Prod.fst = bs.map (fun _ => i) := by
      apply List.map_congr_left
      exact fun e he => of_decide_eq_true (List.mem_filter.mp he).2
    rw [q,List.map_const',outgoing,List.countP_eq_length_filter]
  rw [← r,through,← List.map_append]
  apply List.Perm.map
  apply separate
  intro e he
  have := v.ordered e he
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private theorem join_old (es : List Edge) (i : Nat) :
    (close i (endsAt es i) ++ past es i).Perm (past es (i+1)) := by
  have q : close i (endsAt es i) = es.filter (fun e => e.2 == i) := by
    unfold close endsAt
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (l := es.filter (fun e => e.2 == i))]
    apply List.map_congr_left
    intro e he
    exact Prod.ext rfl (eq_of_beq (List.mem_filter.mp he).2).symm
  rw [q]
  apply separate
  intro e _
  simp only [beq_iff_eq,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private theorem remaining (es : List Edge) (i : Nat) :
    outgoing es i + (wait es (i+1)).length = (wait es i).length := by
  rw [outgoing,List.countP_eq_length_filter,← List.length_append]
  apply List.Perm.length_eq
  apply separate
  intro e _
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  omega


private theorem last_live (v : Valid m es) : liveAt es (m+1) = endsAt es (m+1) := by
  unfold liveAt endsAt
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro e he
  have := v.ordered e he
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]
  omega

private theorem complete {test : Test} (v : Valid m es) (c : Clean m es)
    {fuel left i : Nat} {live : List Nat} {old : List Edge}
    (lo : 0 < i) (hi : i ≤ m+1)
    (budget : left ≤ fuel) (wl : (wait es i).length = left)
    (op : (liveAt es i).Perm live) (cl : (past es i).Perm old)
    (ok : sweep test i left live old fuel = true) :
    ∃ ys, es.Perm ys ∧ test m ys = true := by
  by_cases endpt : i = m + 1
  · subst i
    have nil : wait es (m+1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have := v.ordered e he
      simp only [decide_eq_true_eq]
      omega
    rw [nil,List.length_nil] at wl
    subst left
    have last : finish test (m+1) live old = true := by
      cases fuel <;> simpa [sweep] using ok
    have eq : past es (m+1+1) = es := by
      apply List.filter_eq_self.mpr
      intro e he
      exact decide_eq_true (Nat.lt_succ_of_le (v.ordered _ he).2)
    have p := join_old es (m+1)
    rw [eq] at p
    rw [last_live v] at op
    have pm := p.symm.trans ((op.map (fun a => (a,m+1))).append cl)
    refine ⟨_,pm,?_⟩
    have good := checked_clean c pm
    simp only [finish,Nat.add_sub_cancel,close,good,Bool.not_true,Bool.false_or] at last
    exact last
  have here : i ≤ m := by omega
  obtain ⟨nin,nout,degree⟩ := v.interior i lo here
  have rem := remaining es i
  have pos : 0 < left := by omega
  cases fuel with
  | zero => omega
  | succ f =>
    obtain ⟨⟨a,b⟩,has,kp,bp⟩ :=
      split_all _ _ _ ((split_live v i).trans op)
    have na : incoming es i = a.length := by
      have l := kp.length_eq
      simp only [endsAt,List.length_map] at l
      rw [incoming,List.countP_eq_length_filter,← l]
      exact congrArg List.length (List.filter_congr (fun x _ => Bool.eq_iff_iff.mpr (by simp)))
    have nb : 0 < b.length := by
      rw [← bp.length_eq]
      obtain ⟨e,he,ea,eb⟩ := v.crossing i lo here
      exact List.length_pos_of_mem (List.mem_map.mpr
        ⟨e, List.mem_filter.mpr ⟨he,decide_eq_true ⟨ea,eb⟩⟩, rfl⟩ : e.1 ∈ through es i)
    rw [sweep,if_neg (by simp; omega)] at ok
    have next := List.all_eq_true.mp ok _ has
    have aa : a.isEmpty = false := by cases a <;> simp_all only [List.length_nil, List.isEmpty_nil,List.isEmpty_cons] <;> omega
    have bb : b.isEmpty = false := by cases b <;> simp_all only [List.length_nil, List.isEmpty_nil,List.isEmpty_cons] <;> omega
    simp only [aa,bb,Bool.false_or] at next
    have recOk := List.all_eq_true.mp next (outgoing es i - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel nout] at recOk
    have ok' := Bool.or_eq_true_iff.mp recOk
    have go := ok'.resolve_left (by simp; omega)
    apply complete v c (by omega : 0 < i+1) (by omega) (by omega : left-outgoing es i ≤ f)
      (by omega) _ _ go
    · exact (join_live v i).symm.trans ((List.Perm.refl _).append bp)
    · exact (join_old es i).symm.trans ((kp.map _).append cl)
termination_by fuel


/-- A successful sweep checks some ordering of every possible projection. -/
theorem enumerate_sound {test : Test} (v : Valid m es) (c : Clean m es)
    (ok : enumerate test es.length = true) :
    ∃ ys, es.Perm ys ∧ test m ys = true := by
  have wn : wait es 0 = es :=
    List.filter_eq_self.mpr (fun e _ => decide_eq_true (Nat.zero_le e.1))
  have w := remaining es 0
  rw [wn] at w
  have first : active es 0 = outgoing es 0 := by
    unfold active outgoing
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro e he
    have := v.ordered e he
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  have hn := v.slabs 0 (Nat.zero_le _)
  rw [first] at hn
  have check := List.all_eq_true.mp ok (outgoing es 0 - 2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn] at check
  have none : past es 1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := v.ordered e he
    simp only [decide_eq_true_eq]
    omega
  have nil : through es 0 = [] := by simp [through]
  have q := join_live v 0
  rw [nil,List.append_nil] at q
  exact complete v c (i := 1) (left := es.length - outgoing es 0) (fuel := es.length - outgoing es 0) (by omega) (by omega) (Nat.le_refl _) (by rw [← w,Nat.add_sub_cancel_left])
    q.symm (by rw [none]) check

end Mondrian.Graph
