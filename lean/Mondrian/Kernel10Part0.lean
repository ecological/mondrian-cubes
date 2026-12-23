import Mondrian.Kernel10Data

namespace Mondrian.Graph.Kernel10
open KernelHints
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem pass0 : page0.all (check p) = true := by decide +kernel
theorem pass1 : page1.all (check p) = true := by decide +kernel
theorem pass2 : page2.all (check p) = true := by decide +kernel
theorem pass3 : page3.all (check p) = true := by decide +kernel
theorem pass4 : page4.all (check p) = true := by decide +kernel
theorem pass5 : page5.all (check p) = true := by decide +kernel
theorem pass6 : page6.all (check p) = true := by decide +kernel
theorem pass7 : page7.all (check p) = true := by decide +kernel
theorem pass8 : page8.all (check p) = true := by decide +kernel
theorem pass9 : page9.all (check p) = true := by decide +kernel
theorem pass10 : page10.all (check p) = true := by decide +kernel
theorem pass11 : page11.all (check p) = true := by decide +kernel
theorem pass12 : page12.all (check p) = true := by decide +kernel
theorem pass13 : page13.all (check p) = true := by decide +kernel
theorem pass14 : page14.all (check p) = true := by decide +kernel
theorem pass15 : page15.all (check p) = true := by decide +kernel
theorem pass16 : page16.all (check p) = true := by decide +kernel
theorem pass17 : page17.all (check p) = true := by decide +kernel
theorem pass18 : page18.all (check p) = true := by decide +kernel
theorem pass19 : page19.all (check p) = true := by decide +kernel
theorem pass20 : page20.all (check p) = true := by decide +kernel
theorem pass21 : page21.all (check p) = true := by decide +kernel
theorem pass22 : page22.all (check p) = true := by decide +kernel
theorem pass23 : page23.all (check p) = true := by decide +kernel
theorem pass24 : page24.all (check p) = true := by decide +kernel

end Mondrian.Graph.Kernel10
