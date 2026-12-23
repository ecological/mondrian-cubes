import Mondrian.Primitive

/-! Side conditions apply only to the explicitly listed layouts. -/
namespace Mondrian

def Realizable (n L : Nat) : Prop := ∃ bs, bs.length = n ∧ Perfect L bs

theorem multiple_realizable {n M L : Nat} {bs : List Box}
    (p : Perfect M bs) (len : bs.length = n) (hL : 0 < L) (dvd : M ∣ L) :
    Realizable n L := by
  obtain ⟨k, e⟩ := dvd
  rw [Nat.mul_comm] at e
  have hk : 0 < k := by
    by_cases h : k = 0
    · simp [e,h] at hL
    · omega
  subst L
  exact ⟨bs.map (scaleBox k), by simpa using len, scale_perfect p hk⟩

def FitsFamily (ws : List Witness) (L : Nat) : Prop :=
  ∃ w ∈ ws, Fits w.1 w.2 L

private theorem family_iff {n L : Nat} {ws : List Witness}
    (c : ∀ w ∈ ws, Certified n w) :
    FitsFamily ws L ↔ ∃ w ∈ ws, w.1 ∣ L := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, (c w hw).2.2.fits_iff.mp h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, (c w hw).2.2.fits_iff.mpr h⟩

private theorem of_family {n L : Nat} {ws : List Witness}
    (c : ∀ w ∈ ws, Certified n w) (hL : 0 < L) (f : FitsFamily ws L) :
    Realizable n L := by
  obtain ⟨w, hw, d⟩ := (family_iff c).mp f
  obtain ⟨len, p, _⟩ := c w hw
  exact multiple_realizable p len hL d

theorem fits_family14 {L : Nat} : FitsFamily family14 L ↔ 2520 ∣ L := by
  rw [family_iff family14_certified]
  simp [family14]
  exact Nat.dvd_trans (by decide : 2520 ∣ 5040)

theorem fits_family15 {L : Nat} :
    FitsFamily family15 L ↔ 360 ∣ L ∨ 540 ∣ L ∨ 1260 ∣ L := by
  rw [family_iff family15_certified]
  simp [family15]
  constructor
  · rintro (h|h|h|h|h|h|h|h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl (Nat.dvd_trans (by decide : 360 ∣ 1080) h)
    · exact .inl (Nat.dvd_trans (by decide : 360 ∣ 12600) h)
    · exact .inr (.inr h)
    · exact .inl (Nat.dvd_trans (by decide : 360 ∣ 2520) h)
    · exact .inl (Nat.dvd_trans (by decide : 360 ∣ 75600) h)
    · exact .inl (Nat.dvd_trans (by decide : 360 ∣ 25200) h)
  · rintro (h|h|h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))

theorem realize14 {L : Nat} (hL : 0 < L) (h : 2520 ∣ L) : Realizable 14 L :=
  of_family family14_certified hL (fits_family14.mpr h)

theorem realize15 {L : Nat} (hL : 0 < L) (h : 360 ∣ L ∨ 540 ∣ L ∨ 1260 ∣ L) :
    Realizable 15 L :=
  of_family family15_certified hL (fits_family15.mpr h)

end Mondrian
