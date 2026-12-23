import Mondrian.GraphBase
namespace Mondrian.Graph

def uniform (xs : List Nat) : Bool := xs.all (fun x => x == xs.headD 0)

def banned (ends : List Nat) (born : List Nat) : Bool :=
  (ends.length == 1 && born.length ≤ 4 && uniform born) ||
  (born.length == 1 && ends.length ≤ 4 && uniform ends)

def endsAt (es : List Edge) (t : Nat) := (es.filter (fun e => e.2 == t)).map Prod.fst
def bornAt (es : List Edge) (t : Nat) := (es.filter (fun e => e.1 == t)).map Prod.snd

def Clean (m : Nat) (es : List Edge) : Prop :=
  ∀ t, 0 < t → t ≤ m → banned (endsAt es t) (bornAt es t) = false

end Mondrian.Graph
