import Mathlib

/-!
# A182839: New toothpicks in the H-toothpick structure

Source: https://oeis.org/A182839
The conjecture of Omar E. Pol is that four times the number added at stage n
is the number added to the full-plane hexagonal net at stage n+1 plus twice
the parity of n, for every n at least 2. We write the proposed quotient in ℚ.

All sequences have offset zero. A182839 is the first difference of A182838,
seeded by the diagonal from (0,1) to (1,2) in the first quadrant. Endpoints
on the axes are permitted, but vertical toothpicks on the y-axis are excluded.
A182841 is the first difference of A182840, seeded by a vertical edge on the
full hexagonal net. Growth only adds edges, so integer differences count the
new edges. A010673 has value 0 at even indices and 2 at odd indices.

The hexagonal-net model adapts @julianibarz's A182838 formalization in
https://github.com/lefttosolve2/open-math-agents/pull/108098 under Apache-2.0.
The target, first differences, and correction term are added for A182839.
Credit: @amp2600
-/

namespace OMA.S_oeis_a182839

abbrev Point := ℤ × ℤ
abbrev Edge := Point × Point

/-- Store each edge with its lower endpoint first. -/
def orderedEdge (p q : Point) : Edge :=
  if p.2 < q.2 then (p, q) else (q, p)

/-- The three edges of the hexagonal net at a vertex, in square-grid coordinates. -/
def incidentEdges (p : Point) : Finset Edge :=
  let d : ℤ := if p.2 % 2 = 0 then 1 else -1
  {orderedEdge p (p.1, p.2 + d),
    orderedEdge p (p.1 - 1, p.2 - d),
    orderedEdge p (p.1 + 1, p.2 - d)}

def inQuadrant (e : Edge) : Bool :=
  decide (0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2 ∧
    (e.1.1 ≠ 0 ∨ e.2.1 ≠ 0))

def grow (allowed : Edge → Bool) (picks : Finset Edge) : Finset Edge :=
  let endpoints := picks.biUnion fun e => {e.1, e.2}
  let free := endpoints.filter fun p => ((incidentEdges p ∩ picks).card = 1)
  picks ∪ free.biUnion (fun p => (incidentEdges p).filter fun e => allowed e = true)

def toothpicks (allowed : Edge → Bool) (seed : Edge) : ℕ → Finset Edge
  | 0 => ∅
  | 1 => {seed}
  | n + 2 => grow allowed (toothpicks allowed seed (n + 1))

def a182838 (n : ℕ) : ℕ :=
  (toothpicks inQuadrant ((0, 1), (1, 2)) n).card

def a182840 (n : ℕ) : ℕ :=
  (toothpicks (fun _ => true) ((0, 0), (0, 1)) n).card

/-- Number of quadrant toothpicks added at stage n. -/
def a182839 (n : ℕ) : ℤ := (a182838 n : ℤ) - a182838 (n - 1)

/-- Number of full-plane toothpicks added at stage n. -/
def a182841 (n : ℕ) : ℤ := (a182840 n : ℤ) - a182840 (n - 1)

/-- The alternating sequence 0, 2, 0, 2, … from OEIS A010673. -/
def a010673 (n : ℕ) : ℕ := 2 * (n % 2)

theorem main : ∀ n : ℕ, 2 ≤ n →
    (a182839 n : ℚ) = ((a182841 (n + 1) : ℚ) + (a010673 n : ℚ)) / 4 := by
  sorry

end OMA.S_oeis_a182839
