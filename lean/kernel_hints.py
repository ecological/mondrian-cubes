"""Generate explicit integer suggestions for lean-kernel projection checks.

Run from the Lean project after compiling Mondrian.Newton, e.g.
    lake env python3 kernel_hints.py 4 5 6 7 8 9 10
The generated proofs recheck the whole Lean enumeration. They trust
neither the Python traversal nor the floating-point suggestions.
"""
from pathlib import Path
from collections import Counter
from itertools import product
from tempfile import TemporaryDirectory
import subprocess
import sys

BASE = 10**15


def clean(m, es):
    for i in range(1, m + 1):
        ends = [a for a, b in es if b == i]
        starts = [b for a, b in es if a == i]
        if len(ends) == 1 and len(starts) <= 4 and len(set(starts)) <= 1:
            return False
        if len(starts) == 1 and len(ends) <= 4 and len(set(ends)) <= 1:
            return False
    return True


def advance(state):
    i, left, live, old, fuel = state
    if not left or not fuel:
        yield state
        return
    counts = Counter(live)
    for rev in product(*(range(c + 1) for c in reversed(counts.values()))):
        ns = rev[::-1]
        if not 0 < sum(ns) < len(live):
            continue
        killed = [(a, i) for a, k in zip(counts, ns) for _ in range(k)]
        kept = [a for a, k in zip(counts, ns) for _ in range(counts[a] - k)]
        for k in range(max(1, 3 - len(killed)), left + 1):
            yield i + 1, left - k, [i] * k + kept, killed + old, fuel - 1


def frontier(n, depth):
    states = [(1, n - k, [0] * k, [], n - k) for k in range(2, n + 1)]
    for _ in range(depth):
        states = [
            s
            for state in states
            for s in (
                advance(state)
                if state[0] == 1 or (state[1] >= 3 and state[1] + len(state[2]) >= 8)
                else [state]
            )
        ]
    return states


def sweep(state):
    i, left, live, old, _ = state
    if not left:
        es = [(a, i) for a in live] + old
        if clean(i - 1, es):
            yield i - 1, es
        return
    for child in advance(state):
        yield from sweep(child)


def projections(n):
    for state in frontier(n, 0):
        yield from sweep(state)


def pages(n, depth, capacity):
    page, size = [], 0
    for state in frontier(n, depth):
        weight = sum(1 for _ in sweep(state)) + 1
        if page and size + weight > capacity:
            yield page
            page, size = [], 0
        page.append(state)
        size += weight
    if page:
        yield page


def state_code(state):
    i, left, live, old, fuel = state
    return f"⟨{i}, {left}, {live}, {old}, {fuel}⟩"


def code(m, es):
    for a, b in es:
        m = 100 * m + 10 * a + b
    return m


DRIVER = """import Mondrian.Newton
open Mondrian.Graph

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readFile (args.headD "")
  for line in input.splitOn "\\n" do
    if line != "" then
      let data := ((line.splitOn " ").map fun v => v.toNat!).toArray
      let mut es := []
      for i in [:data[1]!] do es := (data[2+2*i]!,data[3+2*i]!)::es
      let coords := newton data[0]! es
      IO.println (String.intercalate " " (coords.toList.map toString))
"""


def suggestions(graphs):
    with TemporaryDirectory() as d:
        driver = Path(d) / "Driver.lean"
        driver.write_text(DRIVER)
        cases = Path(d) / "cases"
        with cases.open("w") as f:
            for m, es in graphs:
                print(m, len(es), *(x for pair in es for x in pair), file=f)
        rows = subprocess.check_output(
            ["lean", "--run", driver, cases], text=True
        ).splitlines()
    assert len(rows) == len(graphs)
    result = {}
    for (m, es), row in zip(graphs, rows):
        xs = tuple(map(int, row.split()))
        assert len(xs) == m + 2 and xs[0] == 0 and xs[-1] == BASE
        key = code(m, es)
        assert key not in result
        result[key] = xs
    return sorted(result.items())


def tree(rows, depth=0):
    if len(rows) == 1:
        return rows[0][1]
    mid = len(rows) // 2
    lo = tree(rows[:mid], depth + 1)
    hi = tree(rows[mid:], depth + 1)
    pad = "  " * (depth + 1)
    return (f"if k < {rows[mid][0]} then\n{pad}  {lo}\n"
            f"{pad}else\n{pad}  {hi}")


def lookup(rows):
    rows = [(key, "#[" + ", ".join(map(str, xs)) + "]") for key, xs in rows]
    defs = []
    if len(rows) > 128:
        chunks = []
        for i in range(0, len(rows), 96):
            chunk = rows[i:i + 96]
            if len(chunk) == 1:
                chunks.append(chunk[0])
                continue
            defs.append(f"private def pick{i} (k : Nat) : Array Nat :=\n  {tree(chunk)}\n")
            chunks.append((chunk[0][0], f"pick{i} k"))
        rows = chunks
    arg = "k" if len(rows) > 1 else "_k"
    defs.append(f"private def pick ({arg} : Nat) : Array Nat :=\n  {tree(rows)}\n")
    return "\n".join(defs)


def generate(n):
    rows = suggestions(list(projections(n)))
    print(f"Order {n} has {len(rows)} projection suggestions", flush=True)
    depth = {8: 1, 9: 1, 10: 3}.get(n, 0)
    base = "KernelBatches" if depth else "KernelHints"
    text = f"""import Mondrian.{base}
import Mondrian.Products{n}

/-! Generated by kernel_hints.py. Integer arithmetic in the kernel checks
the enumeration using {len(rows)} proposed coordinate arrays. -/
namespace Mondrian.Graph.Kernel{n}
open KernelHints
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
set_option Elab.async false

{lookup(rows)}
def hint (m : Nat) (es : List Edge) : Array Nat := pick (key m es)

"""
    goal = f"""theorem checked : ∃ f : Nat → List Edge → Array Nat,
    enumerate (fun m es => checkWith {n} (Terminal.Join.table Terminal.Products{n}.roots)
      m es (f m es)) {n} = true := by
"""
    if depth:
        blocks = list(pages(n, depth, 70))
        text += f"""private def p := test {n} (Terminal.Join.table Terminal.Products{n}.roots) hint

"""
        for j, block in enumerate(blocks):
            body = ",\n    ".join(map(state_code, block))
            text += f"private def page{j} : List State :=\n  [ {body} ]\n\n"
        names = ", ".join(f"page{j}" for j in range(len(blocks)))
        text += f"""private def chunks := [{names}]

private theorem covers : frontier {n} {depth} = chunks.flatten := by decide +kernel

"""
        for j in range(len(blocks)):
            text += f"""private theorem pass{j} : page{j}.all (check p) = true := by decide +kernel
"""
        text += "\n" + goal + f"  apply batches {n} _ hint covers\n"
        for j in range(len(blocks)):
            text += f"  refine pass pass{j} ?_\n"
        text += "  rfl\n"
    else:
        text += goal + f"  apply verified {n} _ hint\n  decide +kernel\n"
    text += f"\nend Mondrian.Graph.Kernel{n}\n"
    if n == 10:
        # Keep individual kernel replay jobs bounded in size.
        defs, proofs = text.split("private theorem pass0 :", 1)
        defs = defs.replace("private def page", "def page").replace("private def p :=", "def p :=")
        defs = defs.replace("private def chunks", "def chunks").replace("private theorem covers", "theorem covers")
        end = f"\nend Mondrian.Graph.Kernel{n}\n"
        Path(f"Mondrian/Kernel{n}Data.lean").write_text(defs.rstrip() + "\n" + end)
        proofs, conclusion = ("theorem pass0 :" + proofs).split("theorem checked :", 1)
        lines = proofs.replace("private theorem", "theorem").strip().splitlines()
        namespace = f"\nnamespace Mondrian.Graph.Kernel{n}\nopen KernelHints\nset_option maxRecDepth 64000\nset_option maxHeartbeats 100000000\nset_option Elab.async false\n\n"
        imports = []
        for i in range(0, len(lines), 25):
            mod = f"Kernel{n}Part{i // 25}"
            imports.append(f"import Mondrian.{mod}")
            body = f"import Mondrian.Kernel{n}Data\n" + namespace + "\n".join(lines[i:i+25]) + "\n" + end
            Path(f"Mondrian/{mod}.lean").write_text(body)
        text = "\n".join(imports) + "\n" + namespace + "theorem checked :" + conclusion
    Path(f"Mondrian/Kernel{n}.lean").write_text(text)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        generate(int(arg))

