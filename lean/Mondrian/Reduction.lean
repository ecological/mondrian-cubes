import Mondrian.HostCorners
import Mondrian.HostSplit
import Mondrian.Two
import Mondrian.Certificates

/-! Reduction to the class of instances covered by the computer search. -/
namespace Mondrian

theorem Layout.smaller {r : Box} {bs : List Box} (h : Layout r bs)
    (cut : ¬ Uncut r bs) :
    ∃ s xs, Layout s xs ∧ xs.Sublist bs ∧ xs.length < bs.length := by
  obtain ⟨u,v,xs,ys,sx,sy,eq,pu,pv,ix,iy,cx,cy⟩ := split_host h cut
  have hn := three_le_of_layout h
  have nx := cx.nonempty pu
  have ny := cy.nonempty pv
  by_cases hx : 2 ≤ xs.length
  · exact ⟨u,xs,h.restrict sx pu hx ix cx,sx,by omega⟩
  · exact ⟨v,ys,h.restrict sy pv (by omega) iy cy,sy,by omega⟩

/-- Every auxiliary solution contains an uncut auxiliary solution. -/
theorem Layout.uncut_sublayout {r : Box} {bs : List Box} (h : Layout r bs) :
    ∃ s xs, Layout s xs ∧ xs.Sublist bs ∧ Uncut s xs ∧ 4 ≤ xs.length := by
  by_cases nc : Uncut r bs
  · exact ⟨r,bs,h,List.Sublist.refl _,nc,four_le_of_uncut h nc⟩
  · obtain ⟨s,xs,hs,sub,lt⟩ := h.smaller nc
    obtain ⟨t,ys,ht,sub',nc',yh⟩ := hs.uncut_sublayout
    exact ⟨t,ys,ht,sub'.trans sub,nc',yh⟩
termination_by bs.length

theorem Perfect.four_le {L : Nat} {bs : List Box} (p : Perfect L bs) :
    4 ≤ bs.length := by
  obtain ⟨_,_,_,sub,_,bound⟩ := p.layout.uncut_sublayout
  exact Nat.le_trans bound sub.length_le

/-- Exact exclusion still required for the computer-assisted proof.
This is a proposition and no proof of it is asserted in this project. -/
def UncutExclusion : Prop :=
  ∀ (r : Box) (bs : List Box), Layout r bs → Uncut r bs →
    4 ≤ bs.length → bs.length ≤ 13 → False

def Minimum (n : Nat) : Prop :=
  (∃ L bs, Perfect L bs ∧ bs.length = n) ∧
  (∀ L bs, Perfect L bs → n ≤ bs.length)

/-- The four-through-thirteen exclusion is an explicit argument. -/
theorem minimum_of_exclusion (exclude : UncutExclusion) : Minimum 14 := by
  refine ⟨⟨2520, class_14_1, class_14_1_perfect, rfl⟩, ?_⟩
  intro L bs p
  obtain ⟨r,xs,h,sub,nc,lo⟩ := p.layout.uncut_sublayout
  have hi := sub.length_le
  have hbig : ¬ xs.length ≤ 13 := exclude r xs h nc lo
  omega

end Mondrian
