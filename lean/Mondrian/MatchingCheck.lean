import Mondrian.Matching

namespace Mondrian.Terminal

variable {V D : Nat} {s : Spectra} {ts : List Shape}

theorem reorder_compatible (p : Axes) (h : ts.Pairwise (Compatible D)) :
    (ts.map p.apply).Pairwise (Compatible D) := by
  apply List.pairwise_map.mpr
  apply h.imp
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ hc
  cases p <;> simp only [Compatible, Axes.apply, Prod.mk.injEq] at * <;> omega

private theorem any_pair (h : ts.Pairwise (Compatible D)) {a b : Shape}
    (ha : a ∈ ts) (hb : b ∈ ts) : Compatible D a b := by
  by_cases e : b = a
  · exact .inl e.symm
  exact (List.pairwise_cons.mp (h.perm (List.perm_cons_erase ha)
    (by intro u v huv; unfold Compatible at huv ⊢; rcases huv with eq | sum; exact .inl eq.symm; right; omega))).1 b ((List.mem_erase_of_ne e).mpr hb)

def required (V : Nat) (s : Spectra) (p : Axes) (a : Shape) : Bool :=
  let t := p.reorder s
  let x := (p.apply a).1
  let opts := slots V x t.2.1 t.2.2
  decide (opts.length ≤ t.1.count x ∧ p.apply a ∈ opts)

private theorem mem_required (q : Pairing V s ts) {a : Shape} {p : Axes}
    (ok : required V s p a = true) : a ∈ ts := by
  simp only [required, decide_eq_true_eq] at ok
  have hm := (q.reorder p).forced (p.apply a).1 ok.1 ok.2
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
  exact injective p b a e ▸ hb

private theorem at_most_one (q : Pairing V s ts) {a b : Shape}
    (ha : a ∈ ts) (hb : b ∈ ts) (e : a.1 = b.1) (count : s.1.count a.1 < 2) : a = b := by
  by_cases same : a = b
  · exact same
  have ha' : a ∈ fiber ts a.1 := List.mem_filter.mpr ⟨ha,by simp⟩
  have hb' : b ∈ fiber ts a.1 := List.mem_filter.mpr ⟨hb, by simp [e]⟩
  have hm := (List.mem_erase_of_ne (Ne.symm same)).mpr hb'
  have len := List.length_pos_of_mem hm
  rw [List.length_erase_of_mem ha', q.size] at len
  omega

inductive Reason where
  | short (p : Axes) (x : Nat)
  | clash (p : Axes) (a : Shape) (q : Axes) (b : Shape)
  | repeated (p : Axes) (a : Shape) (q : Axes) (b : Shape) (r : Axes)

def rejects (V D : Nat) (s : Spectra) : Reason → Bool
  | .short p x =>
    let t := p.reorder s
    decide (t.1.count x > (slots V x t.2.1 t.2.2).length)
  | .clash p a q b =>
    required V s p a && required V s q b && decide (¬ Compatible D a b)
  | .repeated p a q b r =>
    required V s p a && required V s q b &&
    decide (a ≠ b ∧ (r.apply a).1 = (r.apply b).1 ∧
      (r.reorder s).1.count (r.apply a).1 < 2)

theorem rejects_sound (h : Pairing V s ts) (c : ts.Pairwise (Compatible D))
    {w : Reason} (ok : rejects V D s w = true) : False := by
  cases w with
  | short p x =>
    simp only [rejects, decide_eq_true_eq] at ok
    exact Nat.not_lt_of_ge ((h.reorder p).capacity x) ok
  | clash p a q b =>
    simp only [rejects, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.2 (any_pair c (mem_required h ok.1.1) (mem_required h ok.1.2))
  | repeated p a q b r =>
    simp only [rejects, Bool.and_eq_true, decide_eq_true_eq] at ok
    have ha := List.mem_map_of_mem (f := r.apply) (mem_required h ok.1.1)
    have hb := List.mem_map_of_mem (f := r.apply) (mem_required h ok.1.2)
    exact ok.2.1 (injective r a b (at_most_one (h.reorder r) ha hb ok.2.2.1 ok.2.2.2))

def checked (V D : Nat) (rows : List (Spectra × Reason)) : Bool :=
  rows.all (fun c => rejects V D c.1 c.2)

end Mondrian.Terminal
