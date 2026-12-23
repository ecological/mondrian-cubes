import Mondrian.Terminal

/-!
For any fixed axial length, distinct equal-volume shapes must occupy
different slots in a finite list of candidate triples. A shortage is an
immediate contradiction. If there is equality, each slot is mandatory.
-/

namespace Mondrian.Terminal

abbrev Spectra := List Nat × List Nat × List Nat

def Axes.reorder (p : Axes) (s : Spectra) : Spectra :=
  let (x,y,z) := s
  match p with
  | .xyz => (x,y,z)
  | .xzy => (x,z,y)
  | .yxz => (y,x,z)
  | .yzx => (y,z,x)
  | .zxy => (z,x,y)
  | .zyx => (z,y,x)

def product (a : Shape) := a.1 * a.2.1 * a.2.2

/-- A pairing of three one-dimensional lists into distinct equal-volume shapes. -/
structure Pairing (V : Nat) (s : Spectra) (ts : List Shape) : Prop where
  positive : 0 < V
  unique : ts.Nodup
  volume : ∀ t ∈ ts, product t = V
  x : (ts.map Prod.fst).Perm s.1
  y : (ts.map (fun t => t.2.1)).Perm s.2.1
  z : (ts.map (fun t => t.2.2)).Perm s.2.2

variable {V D : Nat} {s : Spectra} {ts : List Shape}

theorem injective (p : Axes) (a b : Shape) (eq : p.apply a = p.apply b) : a = b := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨u,v,w⟩ := b
  cases p <;> simp only [Axes.apply, Prod.mk.injEq] at * <;> omega

theorem Pairing.reorder (q : Pairing V s ts) (p : Axes) :
    Pairing V (p.reorder s) (ts.map p.apply) := by
  refine ⟨q.positive, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    exact q.unique.imp (fun h he => h (injective p _ _ he))
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    rw [← q.volume t ht]
    cases p <;> simp only [Axes.apply, product] <;> ac_rfl
  all_goals
    cases p <;> simp only [List.map_map, Function.comp_def, Axes.apply, Axes.reorder] <;>
      first | exact q.x | exact q.y | exact q.z

private theorem card_le {α : Type} [DecidableEq α] {as bs : List α}
    (nd : as.Nodup) (sub : as ⊆ bs) : as.length ≤ bs.length := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp nd
    have hm := sub (List.mem_cons_self ..)
    have ss : as ⊆ bs.erase a := by
      intro c hc
      have ne : c ≠ a := by rintro rfl; exact ha hc
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem a hc))
    have h := ih hn ss
    rw [List.length_erase_of_mem hm] at h
    have := List.length_pos_of_mem hm
    rw [List.length_cons]
    omega

private theorem reverse_sub {α : Type} [DecidableEq α] {as bs : List α}
    (nd : as.Nodup) (sub : as ⊆ bs) (h : bs.length ≤ as.length) : bs ⊆ as := by
  intro a ha
  by_cases e : a ∈ as
  · exact e
  · have sub' : a :: as ⊆ bs := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact sub hb'
    have := card_le (List.nodup_cons.mpr ⟨e,nd⟩) sub'
    rw [List.length_cons] at this
    omega

def slots (V x : Nat) (Y Z : List Nat) : List Shape :=
  Y.eraseDups.filterMap fun y =>
    let z := V / (x * y)
    if x * y * z = V ∧ z ∈ Z then some (x,y,z) else none

def fiber (ts : List Shape) (x : Nat) := ts.filter (fun t => t.1 == x)

theorem Pairing.size (q : Pairing V s ts) (x : Nat) :
    (fiber ts x).length = s.1.count x := by
  rw [← q.x.count_eq, List.count_eq_length_filter, List.filter_map, List.length_map]
  rfl

theorem Pairing.sub (q : Pairing V s ts) (x : Nat) :
    fiber ts x ⊆ slots V x s.2.1 s.2.2 := by
  rintro ⟨u,y,z⟩ ht
  obtain ⟨ht, hx⟩ := List.mem_filter.mp ht
  change (u == x) = true at hx
  have e : u = x := beq_iff_eq.mp hx
  subst u
  have vol : x*y*z = V := q.volume _ ht
  have hy : y ∈ s.2.1 := q.y.subset (List.mem_map.mpr ⟨_,ht,rfl⟩)
  have hz : z ∈ s.2.2 := q.z.subset (List.mem_map.mpr ⟨_,ht,rfl⟩)
  have prodpos : 0 < x*y := Nat.pos_of_mul_pos_right (vol.symm ▸ q.positive : 0 < x*y*z)
  have eq : V/(x*y) = z := Nat.div_eq_of_eq_mul_right prodpos vol.symm
  exact List.mem_filterMap.mpr ⟨y, List.mem_eraseDups.mpr hy, by simp [eq, vol, hz]⟩

theorem Pairing.capacity (q : Pairing V s ts) (x : Nat) :
    s.1.count x ≤ (slots V x s.2.1 s.2.2).length := by
  rw [← q.size]
  exact card_le (q.unique.sublist List.filter_sublist) (q.sub x)

theorem Pairing.forced (q : Pairing V s ts) (x : Nat)
    (tight : (slots V x s.2.1 s.2.2).length ≤ s.1.count x) :
    slots V x s.2.1 s.2.2 ⊆ ts := by
  rw [← q.size] at tight
  exact List.Subset.trans (reverse_sub (q.unique.sublist List.filter_sublist) (q.sub x) tight)
    List.filter_sublist.subset

end Mondrian.Terminal
