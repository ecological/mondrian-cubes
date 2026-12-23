import Mondrian.GraphBase
import Mondrian.HostCorners

/-! Compress all axial endpoints to consecutive ranks. The resulting graph
satisfies the incidence, crossing, and slab conditions used to enumerate
the possible one-dimensional projections of an uncut layout. -/
namespace Mondrian.Graph

variable {r : Box} {bs : List Box} {d : Axis} {m : Nat} {rank coord : Nat → Nat}

private def vertices (r : Box) (bs : List Box) (d : Axis) :=
  (List.range (d.stop r + 1)).filter fun t =>
    decide (t = d.start r ∨ t = d.stop r) ||
      bs.any (fun b => decide (t = d.start b ∨ t = d.stop b))

private theorem vertex {t : Nat} :
    t ∈ vertices r bs d ↔ t ≤ d.stop r ∧ (t = d.start r ∨ t = d.stop r ∨
      ∃ b ∈ bs, t = d.start b ∨ t = d.stop b) := by
  simp only [vertices, List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Nat.lt_succ_iff, or_assoc]

private def atRank (vs : List Nat) (i : Nat) := vs[i]?.getD 0

private theorem at_index {vs : List Nat} {t : Nat} (h : t ∈ vs) :
    atRank vs (vs.idxOf t) = t := by
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : x = t
    · subst x; simp [atRank]
    have n : (x == t) = false := by simp [e]
    simpa [atRank, List.idxOf_cons, n] using ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

private theorem at_strict {vs : List Nat} (h : vs.Pairwise (· < ·))
    {i j : Nat} (lt : i < j) (hi : j < vs.length) : atRank vs i < atRank vs j := by
  unfold atRank
  rw [List.getElem?_eq_getElem (Nat.lt_trans lt hi), List.getElem?_eq_getElem hi]
  exact List.pairwise_iff_getElem.mp h i j (Nat.lt_trans lt hi) hi lt

private theorem at_mem {vs : List Nat} {i : Nat} (hi : i < vs.length) :
    atRank vs i ∈ vs := by
  unfold atRank
  rw [List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem index_at {vs : List Nat} (h : vs.Pairwise (· < ·)) {i : Nat}
    (hi : i < vs.length) : vs.idxOf (atRank vs i) = i := by
  have mem := at_mem hi
  have ti := List.idxOf_lt_length_of_mem mem
  have eq := at_index mem
  rcases Nat.lt_trichotomy (vs.idxOf (atRank vs i)) i with lt | e | gt
  · exact False.elim ((Nat.ne_of_lt (at_strict h lt hi)) eq)
  · exact e
  · exact False.elim ((Nat.ne_of_lt (at_strict h gt ti)) eq.symm)

theorem mem_internal {i m : Nat} : i ∈ internal m ↔ 0 < i ∧ i ≤ m := by
  simp only [internal, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j,hj,e⟩; omega
  · intro bounds; exact ⟨i-1,by omega,by omega⟩

private theorem covers_levels (left : coord 0 = d.start r) (right : coord (m+1) = d.stop r)
    (strict : ∀ i j, i < j → j ≤ m+1 → coord i < coord j)
    (ends : ∀ b ∈ bs, ∀ t, t = d.start b ∨ t = d.stop b →
      ∃ i, i ≤ m+1 ∧ coord i = t) :
    Proposal.Levels r bs d ((internal m).map coord) := by
  constructor
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    have mono : (internal m).Pairwise (· < ·) :=
      List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun lt => Nat.succ_lt_succ lt))
    exact mono.imp_of_mem (fun _ hj lt => Nat.ne_of_lt (strict _ _ lt
      (Nat.le_succ_of_le (mem_internal.mp hj).2)))
  intro b hb
  have aux (t : Nat) (ht : t = d.start b ∨ t = d.stop b) :
      t ∈ (internal m).map coord ∨ t = d.start r ∨ t = d.stop r := by
    obtain ⟨i,hi,rfl⟩ := ends b hb t ht
    by_cases zero : i = 0
    · exact .inr (.inl (zero ▸ left))
    by_cases top : i = m+1
    · exact .inr (.inr (top ▸ right))
    exact .inl (List.mem_map.mpr ⟨i, mem_internal.mpr (by omega), rfl⟩)
  exact ⟨aux _ (.inl rfl),aux _ (.inr rfl)⟩

private theorem compress (h : Layout r bs) (d : Axis) :
    ∃ (m : Nat) (rank coord : Nat → Nat), Encoding r bs d m rank coord ∧
      (∀ b ∈ bs, rank (d.start b) ≤ m+1 ∧ rank (d.stop b) ≤ m+1) ∧
      (∀ i, 0 < i → i ≤ m → ∃ b ∈ bs, coord i = d.start b ∨ coord i = d.stop b) := by
  let vs := vertices r bs d
  let rank := fun t => vs.idxOf t
  let coord := atRank vs
  have sorted : vs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have bounds (t : Nat) (ht : t ∈ vs) : d.start r ≤ t ∧ t ≤ d.stop r := by
    obtain ⟨hi,or⟩ := vertex.mp ht
    refine ⟨?_,hi⟩
    rcases or with e|e|⟨b,hb,e⟩
    · omega
    · unfold Axis.stop at *; omega
    · have := d.bounds (h.inside b hb)
      unfold Axis.stop at *
      omega
  have hr : d.start r < d.stop r := Nat.lt_add_of_pos_right (d.width_pos h.positive)
  have lmem : d.start r ∈ vs := vertex.mpr ⟨Nat.le_of_lt hr, .inl rfl⟩
  have rmem : d.stop r ∈ vs := vertex.mpr ⟨Nat.le_refl _, .inr (.inl rfl)⟩
  have lidx : rank (d.start r) < vs.length := List.idxOf_lt_length_of_mem lmem
  have ridx : rank (d.stop r) < vs.length := List.idxOf_lt_length_of_mem rmem
  have li : rank (d.start r) = 0 := by
    by_cases lt : 0 < rank (d.start r)
    · have e := at_strict sorted lt lidx
      have := bounds _ (at_mem (Nat.lt_trans lt lidx))
      change atRank vs 0 < atRank vs (vs.idxOf (d.start r)) at e
      rw [at_index lmem] at e
      omega
    omega
  have ri : rank (d.stop r) + 1 = vs.length := by
    by_cases lt : rank (d.stop r) + 1 < vs.length
    · have e := at_strict sorted (Nat.lt_succ_self _) lt
      have := bounds _ (at_mem lt)
      change atRank vs (vs.idxOf (d.stop r)) < atRank vs (rank (d.stop r) + 1) at e
      rw [at_index rmem] at e
      omega
    omega
  have z : coord 0 = d.start r := by rw [← li]; exact at_index lmem
  have z' : coord (rank (d.stop r)) = d.stop r := at_index rmem
  have ne : rank (d.stop r) ≠ 0 := by intro e; rw [e,z] at z'; omega
  let m := vs.length - 2
  have hi : rank (d.stop r) = m+1 := by unfold m; omega
  have last : coord (m+1) = d.stop r := hi ▸ z'
  have strict (i j : Nat) (hij : i < j) (hj : j ≤ m+1) : coord i < coord j :=
    at_strict sorted hij (by omega)
  have mem (b : Box) (hb : b ∈ bs) (t : Nat) (e : t = d.start b ∨ t = d.stop b) :
      t ∈ vs := by
    have := d.bounds (h.inside b hb)
    apply vertex.mpr
    refine ⟨?_,.inr (.inr ⟨b,hb,e⟩)⟩
    unfold Axis.stop at *
    omega
  have up (t : Nat) (ht : t ∈ vs) : rank t ≤ m+1 := by
    have : rank t < vs.length := List.idxOf_lt_length_of_mem ht
    omega
  refine ⟨m,rank,coord,⟨li,hi,z,last,strict,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun i ile => index_at sorted (by omega)
  · exact fun b hb => at_index (mem b hb _ (.inl rfl))
  · exact fun b hb => at_index (mem b hb _ (.inr rfl))
  · apply covers_levels z last strict
    intro b hb t e
    exact ⟨rank t, up t (mem b hb t e), at_index (mem b hb t e)⟩
  · exact fun b hb => ⟨up _ (mem b hb _ (.inl rfl)), up _ (mem b hb _ (.inr rfl))⟩
  · intro i lo up
    have p : coord i ∈ vs := at_mem (by omega)
    have low := strict 0 i lo (by omega)
    have high := strict i (m+1) (by omega) (by omega)
    exact ((vertex.mp p).2.resolve_left (by omega)).resolve_left (by omega)

private theorem transition (h : Layout r bs) (d : Axis) (t : Nat)
    (lo : d.start r < t) (hi : t < d.stop r)
    (hit : ∃ b ∈ bs, t = d.start b ∨ t = d.stop b) :
    let E := bs.filter (fun b => decide (d.stop b = t))
    let S := bs.filter (fun b => decide (d.start b = t))
    1 ≤ E.length ∧ 1 ≤ S.length ∧ 3 ≤ E.length + S.length := by
  let E := bs.filter (fun b => decide (d.stop b = t))
  let S := bs.filter (fun b => decide (d.start b = t))
  have memE (b : Box) : b ∈ E ↔ b ∈ bs ∧ d.stop b = t := by simp [E]
  have memS (b : Box) : b ∈ S ↔ b ∈ bs ∧ d.start b = t := by simp [S]
  have bal : (E.map d.area).sum = (S.map d.area).sum := h.balance d t lo hi
  have empty (ys : List Box) (sub : ys ⊆ bs) : (ys.map d.area).sum = 0 ↔ ys.length = 0 := by
    cases ys with
    | nil => simp
    | cons a ys =>
      have pos := d.area_pos (h.inside a (sub (by simp))).1
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have eqE := empty E (fun _ h => ((memE _).mp h).1)
  have eqS := empty S (fun _ h => ((memS _).mp h).1)
  have total : 0 < E.length + S.length := by
    obtain ⟨b,hb,eq|eq⟩ := hit
    · have := List.length_pos_of_mem ((memS b).mpr ⟨hb,eq.symm⟩)
      omega
    · have := List.length_pos_of_mem ((memE b).mpr ⟨hb,eq.symm⟩)
      omega
  change 1 ≤ E.length ∧ 1 ≤ S.length ∧ 3 ≤ E.length + S.length
  by_cases large : 3 ≤ E.length + S.length
  · omega
  obtain ⟨a,ea⟩ := List.length_eq_one_iff.mp (show E.length = 1 by omega)
  obtain ⟨b,eb⟩ := List.length_eq_one_iff.mp (show S.length = 1 by omega)
  obtain ⟨ha,sa⟩ := (memE a).mp (by simp [ea])
  obtain ⟨hb,sb⟩ := (memS b).mp (by simp [eb])
  exfalso
  apply h.no_single_transition d t a b ha hb sa sb
  · intro c hc e
    have := (memE c).mpr ⟨hc,e⟩
    simpa [ea] using this
  · intro c hc e
    have := (memS c).mpr ⟨hc,e⟩
    simpa [eb] using this

private theorem two_active (h : Layout r bs) (nc : Uncut r bs) (d : Axis) (t : Nat)
    (ht : d.active t r) :
    2 ≤ (bs.filter (fun b => decide (d.active t b))).length := by
  have area := h.slice_area d t ht
  have p := d.area_pos h.positive
  generalize ef : bs.filter (fun b => decide (d.active t b)) = xs at *
  cases xs with
  | nil => simp at area; omega
  | cons b ys =>
    cases ys with
    | cons => simp
    | nil =>
      have hb := (List.mem_filter.mp (show b ∈ bs.filter (fun b => decide (d.active t b))
        by simp [ef])).1
      have split := no_double_span_in_host h nc b hb
      have i := h.inside b hb
      have bp := d.next.width_pos h.positive
      have rp := d.prev.width_pos h.positive
      have le (a : Axis) : a.width b ≤ a.width r := by
        have := a.bounds i
        unfold Axis.stop at *
        omega
      have less : d.next.width b < d.next.width r ∨ d.prev.width b < d.prev.width r := by
        cases d <;> simp only [Axis.next,Axis.prev,Axis.width] <;> omega
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at area
      exfalso
      apply Nat.ne_of_lt _ area
      rcases less with l|l
      · exact Nat.mul_lt_mul_of_lt_of_le l (le _) rp
      · exact Nat.mul_lt_mul_of_le_of_lt (le _) l bp

private def upto (es : List Edge) (f : Edge → Nat) (i : Nat) :=
  es.countP fun e => decide (f e ≤ i)

private theorem more (es : List Edge) (f : Edge → Nat) (i : Nat) :
    upto es f (i+1) = upto es f i + es.countP (fun e => decide (f e = i+1)) := by
  unfold upto
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> split <;> split <;> omega

private theorem budget {es : List Edge}
    (ordered : ∀ e ∈ es, e.1 < e.2 ∧ e.2 ≤ m + 1)
    (int : ∀ t, 0 < t → t ≤ m →
      1 ≤ incoming es t ∧ 1 ≤ outgoing es t ∧ 3 ≤ incoming es t + outgoing es t)
    (slabs : ∀ t, t ≤ m → 2 ≤ active es t) :
    3 * m + 4 ≤ 2 * es.length := by
  have zero : active es 0 = upto es Prod.fst 0 := by
    apply List.countP_congr
    intro e he
    have := ordered e he
    simp only [decide_eq_true_eq]
    omega
  have last : active es m = incoming es (m+1) := by
    apply List.countP_congr
    intro e he
    have := ordered e he
    simp only [decide_eq_true_eq]
    omega
  have step (i : Nat) (hi : i ≤ m) :
      3 * i + 2 ≤ upto es Prod.fst i + upto es Prod.snd i := by
    induction i with
    | zero => have := slabs 0 hi; omega
    | succ i ih =>
      have prev := ih (by omega)
      have degree := (int (i+1) (by omega) hi).2.2
      unfold incoming outgoing at degree
      rw [more, more es Prod.snd]
      omega
  have end1 := step m (Nat.le_refl _)
  have end2 := slabs m (Nat.le_refl _)
  have extra : upto es Prod.snd (m+1) = upto es Prod.snd m + incoming es (m+1) :=
    more _ _ _
  have ls : upto es Prod.fst m ≤ es.length := List.countP_le_length
  have le : upto es Prod.snd (m+1) ≤ es.length := List.countP_le_length
  omega

private theorem reflects (enc : Encoding r bs d m rank coord) {i j : Nat}
    (hi : i ≤ m+1) (hj : j ≤ m+1) : i < j ↔ coord i < coord j := by
  refine ⟨fun lt => enc.strict _ _ lt hj, ?_⟩
  intro lt
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact e
  · subst i; omega
  · have := enc.strict _ _ e hi
    omega

/-- Every uncut layout is represented by an ordered directed multigraph
with the specified incidence budget. No generic-position assumption is used. -/
theorem project (h : Layout r bs) (nc : Uncut r bs) (d : Axis) :
    ∃ (m : Nat) (rank coord : Nat → Nat), Encoding r bs d m rank coord ∧
      Valid m (edges d bs rank) := by
  obtain ⟨m,rank,coord,enc,up,hit⟩ := compress h d
  let es := edges d bs rank
  have limits (i : Nat) (hi : i ≤ m) : coord i < d.stop r := by
    rw [← enc.endCoord]
    exact enc.strict _ _ (by omega) (by omega)
  have lower (i : Nat) (lo : 0 < i) (hi : i ≤ m) : d.start r < coord i := by
    rw [← enc.beginCoord]
    exact enc.strict _ _ lo (by omega)
  have ordered : ∀ e ∈ es, e.1 < e.2 ∧ e.2 ≤ m+1 := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    have t := up b hb
    refine ⟨(reflects enc t.1 t.2).mpr ?_, t.2⟩
    rw [enc.start b hb, enc.stop b hb]
    exact Nat.lt_add_of_pos_right (d.width_pos (h.inside b hb).1)
  have int (i : Nat) (lo : 0 < i) (hi : i ≤ m) :
      1 ≤ incoming es i ∧ 1 ≤ outgoing es i ∧ 3 ≤ incoming es i + outgoing es i := by
    have en : incoming es i = (bs.filter fun b => decide (d.stop b = coord i)).length := by
      unfold incoming es edges
      rw [List.countP_map,← List.countP_eq_length_filter]
      apply List.countP_congr
      intro b hb
      simp only [Function.comp_apply,edge,decide_eq_true_eq]
      exact ⟨fun eq => by rw [← eq,enc.stop b hb], fun eq => by rw [eq,enc.inverse i (by omega)]⟩
    have st : outgoing es i = (bs.filter fun b => decide (d.start b = coord i)).length := by
      unfold outgoing es edges
      rw [List.countP_map,← List.countP_eq_length_filter]
      apply List.countP_congr
      intro b hb
      simp only [Function.comp_apply,edge,decide_eq_true_eq]
      exact ⟨fun eq => by rw [← eq,enc.start b hb], fun eq => by rw [eq,enc.inverse i (by omega)]⟩
    rw [en,st]
    exact transition h d (coord i) (lower i lo hi) (limits i hi) (hit i lo hi)
  have slabs (i : Nat) (hi : i ≤ m) : 2 ≤ active es i := by
    have ne : d.start r ≤ coord i := by
      by_cases z : i = 0
      · rw [z,enc.beginCoord]
        exact Nat.le_refl _
      exact Nat.le_of_lt (lower i (by omega) hi)
    have eq : active es i = (bs.filter fun b => decide (d.active (coord i) b)).length := by
      unfold active es edges
      rw [List.countP_map,← List.countP_eq_length_filter]
      apply List.countP_congr
      intro b hb
      simp only [Function.comp_apply,edge,decide_eq_true_eq,Axis.active]
      have st := reflects enc (i := i) (by omega) (up b hb).1
      have en := reflects enc (i := i) (by omega) (up b hb).2
      rw [enc.start b hb] at st
      rw [enc.stop b hb] at en
      omega
    rw [eq]
    exact two_active h nc d _ ⟨ne,limits i hi⟩
  refine ⟨m,rank,coord,enc,ordered,int,?_,slabs,budget ordered int slabs⟩
  intro i lo hi
  have at_cut : ∀ t, d.start r < t → t < d.stop r →
      ∃ b ∈ bs, d.start b < t ∧ t < d.stop b := by
    cases d
    · exact nc.1
    · exact nc.2.1
    · exact nc.2.2
  obtain ⟨b,hb,lt,gt⟩ := at_cut _ (lower i lo hi) (limits i hi)
  refine ⟨edge d rank b,List.mem_map.mpr ⟨b,hb,rfl⟩,
    (reflects enc (up b hb).1 (j := i) (by omega)).mpr ?_,
    (reflects enc (i := i) (by omega) (up b hb).2).mpr ?_⟩
  · rwa [enc.start b hb]
  · rwa [enc.stop b hb]

end Mondrian.Graph
