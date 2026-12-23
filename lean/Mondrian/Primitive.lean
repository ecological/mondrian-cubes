import Mondrian.Certificates
import Mondrian.Scale

/-! A length invariant for the published solutions. -/
namespace Mondrian

def lengths (bs : List Box) : List Nat :=
  bs.flatMap (fun b => [b.dx, b.dy, b.dz])

/-- GCD of the side and every piece length. -/
def Primitive (L : Nat) (bs : List Box) : Prop :=
  (lengths bs).foldr Nat.gcd L = 1

/-- All normalized piece lengths have integer representatives on the target grid. -/
def Fits (L : Nat) (bs : List Box) (M : Nat) : Prop :=
  ∀ x ∈ lengths bs, L ∣ M * x

private theorem gcdDiv {L M : Nat} {xs : List Nat}
    (h : ∀ x ∈ xs, L ∣ M * x) : L ∣ M * xs.foldr Nat.gcd L := by
  induction xs with
  | nil => exact Nat.dvd_mul_left L M
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    rw [List.foldr_cons, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hx (ih ht)

theorem Primitive.fits_iff {L M : Nat} {bs : List Box} (p : Primitive L bs) :
    Fits L bs M ↔ L ∣ M := by
  constructor
  · intro h
    have g := gcdDiv h
    unfold Primitive at p
    rwa [p, Nat.mul_one] at g
  · intro h x _
    exact Nat.dvd_trans h (Nat.dvd_mul_right M x)

/-- Equal normalized length sets are necessary even if one ignores all
incidence data, multiplicities and axis labels. -/
def LengthMatch (L : Nat) (bs : List Box) (M : Nat) (cs : List Box) : Prop :=
  (∀ x ∈ lengths bs, ∃ y ∈ lengths cs, M * x = L * y) ∧
  (∀ y ∈ lengths cs, ∃ x ∈ lengths bs, L * y = M * x)

theorem same_primitive_side {L M : Nat} {bs cs : List Box}
    (p : Primitive L bs) (q : Primitive M cs) (e : LengthMatch L bs M cs) : L = M :=
  Nat.dvd_antisymm
    (p.fits_iff.mp fun x hx => by
      obtain ⟨y,_,hy⟩ := e.1 x hx
      exact ⟨y,hy⟩)
    (q.fits_iff.mp fun y hy => by
      obtain ⟨x,_,hx⟩ := e.2 y hy
      exact ⟨x,hx⟩)

abbrev Witness := Nat × List Box

def Certified (n : Nat) (w : Witness) : Prop :=
  w.2.length = n ∧ Perfect w.1 w.2 ∧ Primitive w.1 w.2

def family14 : List Witness :=
  [(2520, class_14_1), (5040, class_14_2)]

def family15 : List Witness :=
  [(360, class_15_1), (540, class_15_2), (1080, cut_1_x), (12600, cut_1_y),
   (1260, cut_1_z), (2520, cut_2_x), (75600, cut_2_y), (25200, cut_2_z)]

theorem family14_certified : ∀ w ∈ family14, Certified 14 w := by
  simp only [family14, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨rfl, class_14_1_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, class_14_2_perfect, by unfold Primitive; decide +kernel⟩⟩

theorem family15_certified : ∀ w ∈ family15, Certified 15 w := by
  simp only [family15, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨rfl, class_15_1_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, class_15_2_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, cut_1_x_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, cut_1_y_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, cut_1_z_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, cut_2_x_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, cut_2_y_perfect, by unfold Primitive; decide +kernel⟩,
         ⟨rfl, cut_2_z_perfect, by unfold Primitive; decide +kernel⟩⟩

theorem cube51_certified : Certified 51 (514080, cube51) :=
  ⟨rfl, cube51_perfect, by unfold Primitive; decide +kernel⟩

def Separated (a b : Witness) : Prop := ¬ LengthMatch a.1 a.2 b.1 b.2

private theorem separated_of_sides {n : Nat} {ws : List Witness}
    (cert : ∀ w ∈ ws, Certified n w)
    (diff : ws.Pairwise (fun a b => a.1 ≠ b.1)) : ws.Pairwise Separated := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt h
  exact List.pairwise_iff_getElem.mp diff i j hi hj lt
    (same_primitive_side (cert _ (List.getElem_mem hi)).2.2 (cert _ (List.getElem_mem hj)).2.2 h)

theorem family14_separated : family14.length = 2 ∧ family14.Pairwise Separated :=
  ⟨rfl, separated_of_sides family14_certified (by decide +kernel)⟩

theorem family15_separated : family15.length = 8 ∧ family15.Pairwise Separated :=
  ⟨rfl, separated_of_sides family15_certified (by decide +kernel)⟩

end Mondrian
