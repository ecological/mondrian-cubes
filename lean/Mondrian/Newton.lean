import Mondrian.GraphBase

/-! Floating-point suggestions for the exact integer verifier.
The solver works on the projection graph. Equal edges are grouped in
lexicographic order to match the arithmetic of the enumeration program.
No accuracy or convergence property of this module is assumed. -/
namespace Mondrian.Graph
namespace Newton

-- Hoist conversion of scientific literals out of the inner loops.
@[noinline] private def zero : Float := 0.0
@[noinline] private def one : Float := 1.0
@[noinline] private def safety : Float := 1.2
@[noinline] private def tolerance : Float := 4.0e-16
@[noinline] private def scale : Float := 1000000000000000.0

private structure Link where
  src : Nat
  dst : Nat
  mult : Float

/-- Flatten the adjacency matrix and traverse it in row order. -/
private def links (n : Nat) (es : List Edge) : Array Link := Id.run do
  let stride := n+1
  let mut adj := Array.replicate (stride * stride) 0
  for (a,b) in es do
    if a < b && b ≤ n then
      let k := a * stride + b
      adj := adj.set! k (adj[k]! + 1)
  let mut result := Array.emptyWithCapacity es.length
  for a in [:n] do
    for b in [a+1:stride] do
      let c := adj[a*stride+b]!
      if c != 0 then
        result := result.push ⟨a,b,c.toUInt64.toFloat⟩
  return result

/-- Solve for internal coordinates. The two exterior coordinates are
fixed. The lower triangle contains the positive Hessian of the negative
log objective, and column n contains the negative gradient. -/
private def solve (n : Nat) (arcs : Array Link) : FloatArray := Id.run do
  let stride := n+1
  let blank := FloatArray.mk (Array.replicate (stride*stride) zero)
  let mut x := FloatArray.emptyWithCapacity stride
  for i in [:stride] do
    x := x.push (i.toUInt64.toFloat / n.toUInt64.toFloat)
  let mut dx := FloatArray.mk (Array.replicate stride zero)
  for _ in [:50] do
    let mut h := blank
    for arc in arcs do
      let i := arc.src
      let j := arc.dst
      let y := one / (x.get! j - x.get! i)
      let u := arc.mult * y
      let w := u * y
      let a := i * stride
      let b := j * stride
      if i != 0 then
        h := h.set! (a+i) (h.get! (a+i) + w)
        h := h.set! (a+n) (h.get! (a+n) - u)
      if j != n then
        h := h.set! (b+j) (h.get! (b+j) + w)
        h := h.set! (b+i) (h.get! (b+i) - w)
        h := h.set! (b+n) (h.get! (b+n) + u)
    -- Symmetric elimination, retaining each subdiagonal entry for the
    -- back substitution in the transposed positions.
    for i in [1:n] do
      let a := i * stride
      let f := one / h.get! (a+i)
      for j in [i+1:n] do
        let b := j * stride
        let e := h.get! (b+i)
        if e != zero then
          let v := e * f
          for k in [i+1:j+1] do
            h := h.set! (b+k) (h.get! (b+k) - h.get! (k*stride+i) * v)
          h := h.set! (b+n) (h.get! (b+n) - h.get! (a+n) * v)
    let mut err := zero
    for rev in [1:n] do
      let i := n - rev
      let a := i * stride
      let mut y := h.get! (a+n)
      for j in [i+1:n] do
        y := y - dx.get! j * h.get! (j*stride+i)
      let step := y / h.get! (a+i)
      dx := dx.set! i step
      err := max err step.abs
    if err < tolerance then break
    let mut dilation := one
    for arc in arcs do
      let i := arc.src
      let j := arc.dst
      dilation := max dilation (safety * (dx.get! i - dx.get! j) / (x.get! j - x.get! i))
    for i in [1:n] do
      x := x.set! i (x.get! i + dx.get! i / dilation)
  return x

end Newton

/-- Candidate vertex coordinates on a grid of scale 10^15.
The argument m counts the internal vertices. -/
def newton (m : Nat) (es : List Edge) : Array Nat := Id.run do
  let n := m+1
  let x := Newton.solve n (Newton.links n es)
  let mut result := (Array.emptyWithCapacity (n+1)).push 0
  for i in [1:n] do
    let z := (x.get! i * Newton.scale).round.toUInt64.toNat
    result := result.push z
  return result.push 1000000000000000

end Mondrian.Graph

