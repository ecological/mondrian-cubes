import Mondrian.Sweep
import Mondrian.Certify
import Mondrian.Newton

namespace Mondrian.Graph

def checkWith (n : Nat) (table : List (List Nat)) (m : Nat) (es : List Edge)
    (u : Array Nat) := certify n m es (fun i => u[i]?.getD 0)
      (fun ws => table.contains ws.mergeSort)

def run (n : Nat) (table : List (List Nat)) :=
  enumerate (fun m es => checkWith n table m es (newton m es)) n

end Mondrian.Graph
