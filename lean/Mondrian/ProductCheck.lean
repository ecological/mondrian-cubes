import Mondrian.MatchingCheck

/-!
A product join that prunes groups using common divisors and common multiples.
The bounds and memberships supplied by the external generator are checked.
The index imposes an order on the three axes only to avoid redundant searches.
-/
namespace Mondrian.Terminal.Join

structure Entry where
  idx : Nat
  xs : List Nat

structure Group (α : Type) where
  first : Nat
  last : Nat
  factor : Nat
  multiple : Nat
  children : List α

abbrev Triple (α : Type) := α × α × α
abbrev One := Group Entry
abbrev Two := Group One
abbrev Three := Group Two
abbrev Four := Group Three

class Inspect (α : Type) where
  entries : α → List Entry
  valid : α → Bool

open Inspect

instance : Inspect Entry where
  entries e := [e]
  valid _ := true

variable {α : Type}

def fits (a : Group α) (x : Entry) : Bool :=
  Nat.ble a.first x.idx && Nat.ble x.idx a.last &&
  Nat.beq (x.xs.prod % a.factor) 0 && Nat.beq (a.multiple % x.xs.prod) 0

instance [Inspect α] : Inspect (Group α) where
  entries a := a.children.flatMap entries
  valid a := a.children.all valid && (a.children.flatMap entries).all (fits a)

def table (roots : List Four) : List (List Nat) :=
  (roots.flatMap entries).map Entry.xs

def expand (T : Nat) (as bs cs : List (Group α)) : List (Triple (Group α)) :=
  as.flatMap fun a =>
    bs.flatMap fun b =>
      if Nat.ble a.first b.last then
        cs.filterMap fun c =>
          if Nat.ble b.first c.last &&
             Nat.beq (T % (a.factor * b.factor * c.factor)) 0 &&
             Nat.beq ((a.multiple * b.multiple * c.multiple) % T) 0 then
            some (a,b,c)
          else none
      else []

def down (T : Nat) (t : Triple (Group (Group α))) : List (Triple (Group α)) :=
  expand T t.1.children t.2.1.children t.2.2.children

def start (T : Nat) (roots : List Four) : List (Triple Three) :=
  (expand T roots roots roots).flatMap (down T)

def leaves (t : Triple One) : List Spectra :=
  t.1.children.flatMap fun x =>
    t.2.1.children.flatMap fun y =>
      if Nat.ble x.idx y.idx then
        t.2.2.children.filterMap fun z =>
          if Nat.ble y.idx z.idx then some (x.xs,y.xs,z.xs) else none
      else []

def finish (T : Nat) (t : Triple Three) : List Spectra :=
  ((down T t).flatMap (down T)).flatMap leaves

def verify (V D : Nat) : List Spectra → List Reason → Bool
  | [], [] => true
  | s :: ss, r :: rs => rejects V D s r && verify V D ss rs
  | _, _ => false

def batch (T V D : Nat) (p : List (Triple Three)) (rs : List Reason) : Bool :=
  verify V D (p.flatMap (finish T)) rs

end Mondrian.Terminal.Join

namespace Mondrian.Terminal.Join

def Passed (T V D : Nat) (pages : List (List (Triple Three))) : Prop :=
  ∀ p ∈ pages, ∃ rs, batch T V D p rs = true

theorem Passed.cons {T V D : Nat} {p : List (Triple Three)} {rs : List Reason}
    {ps : List (List (Triple Three))} (ok : batch T V D p rs = true)
    (tail : Passed T V D ps) : Passed T V D (p :: ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hm
  · exact ⟨rs,ok⟩
  · exact tail q hm

theorem Passed.nil {T V D : Nat} : Passed T V D [] := by
  intro p hp
  cases hp

end Mondrian.Terminal.Join
