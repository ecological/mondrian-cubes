import Mondrian.Kernel10Part0
import Mondrian.Kernel10Part1
import Mondrian.Kernel10Part2
import Mondrian.Kernel10Part3

namespace Mondrian.Graph.Kernel10
open KernelHints
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem checked : ∃ f : Nat → List Edge → Array Nat,
    enumerate (fun m es => checkWith 10 (Terminal.Join.table Terminal.Products10.roots)
      m es (f m es)) 10 = true := by
  apply batches 10 _ hint covers
  refine pass pass0 ?_
  refine pass pass1 ?_
  refine pass pass2 ?_
  refine pass pass3 ?_
  refine pass pass4 ?_
  refine pass pass5 ?_
  refine pass pass6 ?_
  refine pass pass7 ?_
  refine pass pass8 ?_
  refine pass pass9 ?_
  refine pass pass10 ?_
  refine pass pass11 ?_
  refine pass pass12 ?_
  refine pass pass13 ?_
  refine pass pass14 ?_
  refine pass pass15 ?_
  refine pass pass16 ?_
  refine pass pass17 ?_
  refine pass pass18 ?_
  refine pass pass19 ?_
  refine pass pass20 ?_
  refine pass pass21 ?_
  refine pass pass22 ?_
  refine pass pass23 ?_
  refine pass pass24 ?_
  refine pass pass25 ?_
  refine pass pass26 ?_
  refine pass pass27 ?_
  refine pass pass28 ?_
  refine pass pass29 ?_
  refine pass pass30 ?_
  refine pass pass31 ?_
  refine pass pass32 ?_
  refine pass pass33 ?_
  refine pass pass34 ?_
  refine pass pass35 ?_
  refine pass pass36 ?_
  refine pass pass37 ?_
  refine pass pass38 ?_
  refine pass pass39 ?_
  refine pass pass40 ?_
  refine pass pass41 ?_
  refine pass pass42 ?_
  refine pass pass43 ?_
  refine pass pass44 ?_
  refine pass pass45 ?_
  refine pass pass46 ?_
  refine pass pass47 ?_
  refine pass pass48 ?_
  refine pass pass49 ?_
  refine pass pass50 ?_
  refine pass pass51 ?_
  refine pass pass52 ?_
  refine pass pass53 ?_
  refine pass pass54 ?_
  refine pass pass55 ?_
  refine pass pass56 ?_
  refine pass pass57 ?_
  refine pass pass58 ?_
  refine pass pass59 ?_
  refine pass pass60 ?_
  refine pass pass61 ?_
  refine pass pass62 ?_
  refine pass pass63 ?_
  refine pass pass64 ?_
  refine pass pass65 ?_
  refine pass pass66 ?_
  refine pass pass67 ?_
  refine pass pass68 ?_
  refine pass pass69 ?_
  refine pass pass70 ?_
  refine pass pass71 ?_
  refine pass pass72 ?_
  refine pass pass73 ?_
  refine pass pass74 ?_
  refine pass pass75 ?_
  refine pass pass76 ?_
  refine pass pass77 ?_
  refine pass pass78 ?_
  refine pass pass79 ?_
  refine pass pass80 ?_
  refine pass pass81 ?_
  refine pass pass82 ?_
  refine pass pass83 ?_
  refine pass pass84 ?_
  refine pass pass85 ?_
  refine pass pass86 ?_
  refine pass pass87 ?_
  refine pass pass88 ?_
  refine pass pass89 ?_
  refine pass pass90 ?_
  refine pass pass91 ?_
  refine pass pass92 ?_
  refine pass pass93 ?_
  refine pass pass94 ?_
  refine pass pass95 ?_
  refine pass pass96 ?_
  rfl

end Mondrian.Graph.Kernel10
