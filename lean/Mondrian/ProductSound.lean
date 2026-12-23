import Mondrian.ProductCheck

namespace Mondrian.Terminal.Join

open Inspect
variable {α : Type} {T V D : Nat} {x y z : Entry}

private theorem verify_sound {ss : List Spectra} {s : Spectra} {ts : List Shape}
    (h : Pairing V s ts) (c : ts.Pairwise (Compatible D)) (hm : s ∈ ss)
    {rs : List Reason} (hv : verify V D ss rs = true) : False := by
  induction ss generalizing rs with
  | nil => cases hm
  | cons t us ih =>
    cases rs with
    | nil => simp [verify] at hv
    | cons w ws =>
      obtain ⟨e,hv⟩ := Bool.and_eq_true_iff.mp (show (rejects V D t w && verify V D us ws) = true from hv)
      rcases List.mem_cons.mp hm with rfl | h'
      · exact rejects_sound h c e
      · exact ih h' hv

private structure Contains [Inspect α] (a : α) (e : Entry) : Prop where
  valid : Inspect.valid a = true
  mem : e ∈ entries a

private structure Has [Inspect α] (xs : List α) (e : Entry) : Prop where
  valid : xs.all Inspect.valid = true
  mem : e ∈ xs.flatMap entries

private def Linked [Inspect α] (t : Triple α) (x y z : Entry) : Prop :=
  Contains t.1 x ∧ Contains t.2.1 y ∧ Contains t.2.2 z

private theorem Has.some [Inspect α] {as : List α} (h : Has as x) :
    ∃ a ∈ as, Contains a x := by
  obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp h.mem
  exact ⟨a,ha,List.all_eq_true.mp h.valid a ha,m⟩

private theorem Contains.children [Inspect α] {a : Group α} (h : Contains a x) :
    Has a.children x := by
  have hv := h.valid
  change (a.children.all Inspect.valid && (a.children.flatMap entries).all (fits a)) = true at hv
  exact ⟨(Bool.and_eq_true_iff.mp hv).1,h.mem⟩

private theorem Contains.bounds [Inspect α] {a : Group α} (h : Contains a x) :
    a.first ≤ x.idx ∧ x.idx ≤ a.last ∧ a.factor ∣ x.xs.prod ∧ x.xs.prod ∣ a.multiple := by
  have hv := h.valid
  change (a.children.all Inspect.valid && (a.children.flatMap entries).all (fits a)) = true at hv
  have hf := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).2 x h.mem
  simp only [fits,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hf
  exact ⟨hf.1.1.1,hf.1.1.2,Nat.dvd_iff_mod_eq_zero.mpr hf.1.2,Nat.dvd_iff_mod_eq_zero.mpr hf.2⟩

private structure Fits (T : Nat) (x y z : Entry) : Prop where
  xy : x.idx ≤ y.idx
  yz : y.idx ≤ z.idx
  eq : x.xs.prod * y.xs.prod * z.xs.prod = T

private theorem expand_sound [Inspect α] (h : Fits T x y z)
    {as bs cs : List (Group α)} (ha : Has as x) (hb : Has bs y) (hc : Has cs z) :
    ∃ t ∈ expand T as bs cs, Linked t x y z := by
  obtain ⟨a,ha,ax⟩ := ha.some
  obtain ⟨b,hb,by'⟩ := hb.some
  obtain ⟨c,hc,cz⟩ := hc.some
  obtain ⟨a1,a2,a3,a4⟩ := ax.bounds
  obtain ⟨b1,b2,b3,b4⟩ := by'.bounds
  obtain ⟨c1,c2,c3,c4⟩ := cz.bounds
  have ab := Nat.le_trans (Nat.le_trans a1 h.xy) b2
  have bc := Nat.le_trans (Nat.le_trans b1 h.yz) c2
  have div : a.factor * b.factor * c.factor ∣ T := by
    rw [← h.eq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul a3 b3) c3
  have mul : T ∣ a.multiple * b.multiple * c.multiple := by
    rw [← h.eq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul a4 b4) c4
  refine ⟨(a,b,c), ?_, ax, by', cz⟩
  unfold expand
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  rw [if_pos (show Nat.ble a.first b.last = true by simpa only [Nat.ble_eq] using ab)]
  refine List.mem_filterMap.mpr ⟨c,hc,?_⟩
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero,
    bc,div,mul,and_self,if_true]

private theorem down_sound [Inspect α] {t : Triple (Group (Group α))}
    (h : Fits T x y z) (r : Linked t x y z) : ∃ u ∈ down T t, Linked u x y z :=
  expand_sound h r.1.children r.2.1.children r.2.2.children

private theorem leaves_sound {t : Triple One} (h : Fits T x y z) (r : Linked t x y z) :
    (x.xs,y.xs,z.xs) ∈ leaves t := by
  have mem : ∀ {a : One} {x : Entry}, Contains a x → x ∈ a.children := by
    intro a e he
    obtain ⟨e',hm,h'⟩ := List.mem_flatMap.mp he.mem
    change e ∈ [e'] at h'
    rwa [List.mem_singleton.mp h']
  unfold leaves
  refine List.mem_flatMap.mpr ⟨x,mem r.1,List.mem_flatMap.mpr ⟨y,mem r.2.1,?_⟩⟩
  rw [if_pos (show Nat.ble x.idx y.idx = true by simpa only [Nat.ble_eq] using h.xy)]
  refine List.mem_filterMap.mpr ⟨z,mem r.2.2,?_⟩
  simp only [Nat.ble_eq,h.yz,if_true]

private theorem reach {roots : List Four} (h : Fits T x y z)
    (ha : Has roots x) (hb : Has roots y) (hc : Has roots z) :
    (x.xs,y.xs,z.xs) ∈ (start T roots).flatMap (finish T) := by
  obtain ⟨a,ha,ra⟩ := expand_sound h ha hb hc
  obtain ⟨b,hb,rb⟩ := down_sound h ra
  obtain ⟨c,hc,rc⟩ := down_sound h rb
  obtain ⟨d,hd,rd⟩ := down_sound h rc
  refine List.mem_flatMap.mpr ⟨b,List.mem_flatMap.mpr ⟨a,ha,hb⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨d,List.mem_flatMap.mpr ⟨c,hc,hd⟩,leaves_sound h rd⟩

private theorem perm_prod {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons,ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ i j => exact i.trans j

def Listed (roots : List Four) (xs : List Nat) : Prop :=
  ∃ ys, xs.Perm ys ∧ ys ∈ table roots

private theorem from_table {roots : List Four} {xs : List Nat}
    (ok : roots.all valid = true) (m : Listed roots xs) :
    ∃ e, Has roots e ∧ xs.Perm e.xs := by
  obtain ⟨ys,hp,hm⟩ := m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  exact ⟨e,⟨ok,he⟩,hp⟩

theorem exclusion {s : Spectra} {ts : List Shape}
    {roots : List Four} {pages : List (List (Triple Three))}
    (ok : roots.all valid = true) (cov : start T roots = pages.flatten)
    (passes : Passed T V D pages)
    (h : Pairing V s ts) (c : ts.Pairwise (Compatible D))
    (pe : s.1.prod * s.2.1.prod * s.2.2.prod = T)
    (hx : Listed roots s.1) (hy : Listed roots s.2.1) (hz : Listed roots s.2.2) : False := by
  obtain ⟨x,mx,px⟩ := from_table ok hx
  obtain ⟨y,my,py⟩ := from_table ok hy
  obtain ⟨z,mz,pz⟩ := from_table ok hz
  rw [perm_prod px,perm_prod py,perm_prod pz] at pe
  have hp : Pairing V (x.xs,y.xs,z.xs) ts :=
    ⟨h.positive,h.unique,h.volume,h.x.trans px,h.y.trans py,h.z.trans pz⟩
  have aux : ∀ (a b d : Entry) (p : Axes), Has roots a → Has roots b → Has roots d →
      a.idx ≤ b.idx → b.idx ≤ d.idx → a.xs.prod * b.xs.prod * d.xs.prod = T →
      p.reorder (x.xs,y.xs,z.xs) = (a.xs,b.xs,d.xs) → False := by
    intro a b d p ha hb hd ab bd eq r
    have cand := reach ⟨ab,bd,eq⟩ ha hb hd
    rw [cov] at cand
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp cand
    obtain ⟨page,hp',ht'⟩ := List.mem_flatten.mp ht
    obtain ⟨rs,hv⟩ := passes page hp'
    have perm := hp.reorder p
    rw [r] at perm
    apply verify_sound perm (reorder_compatible p c) (ss := page.flatMap (finish T)) _ hv
    exact List.mem_flatMap.mpr ⟨t,ht',hm⟩
  rcases Nat.le_total x.idx y.idx with xy | yx
  · rcases Nat.le_total y.idx z.idx with yz | zy
    · exact aux x y z .xyz mx my mz xy yz pe rfl
    rcases Nat.le_total x.idx z.idx with xz | zx
    · exact aux x z y .xzy mx mz my xz zy (by rw [← pe]; ac_rfl) rfl
    · exact aux z x y .zxy mz mx my zx xy (by rw [← pe]; ac_rfl) rfl
  · rcases Nat.le_total x.idx z.idx with xz | zx
    · exact aux y x z .yxz my mx mz yx xz (by rw [← pe]; ac_rfl) rfl
    rcases Nat.le_total y.idx z.idx with yz | zy
    · exact aux y z x .yzx my mz mx yz zx (by rw [← pe]; ac_rfl) rfl
    · exact aux z y x .zyx mz my mx zy yx (by rw [← pe]; ac_rfl) rfl

end Mondrian.Terminal.Join
