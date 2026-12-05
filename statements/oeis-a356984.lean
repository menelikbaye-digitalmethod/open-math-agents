import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A356984: Number of regions in an equilateral triangle when n internal equilateral triangles are drawn between the 3n points that divide each side into n+1 equal parts

Source: https://oeis.org/A356984
Credit: @alireza-karimi

Conjecture (Scott R. Shannon, Sep 08 2022):
  Conjecture: a(n) = 3*n^2 + 1 for equilateral triangles that only contain simple vertices when cut
  by n internal equilateral triangles. This is never the case if (n + 1) mod 3 = 0 for n > 3.

Formalization notes:
* Offset 0 (`a(0) = 1, a(1) = 4, a(2) = 13, a(3) = 28, a(4) = 49, a(5) = 70, ...`).
* The outer equilateral triangle has corners `A = (0, 0)`, `B = (1, 0)`, `C = (1/2, √3/2)` in
  `ℝ × ℝ` (matching `oeis-a357007`), with open interior
  `openTri = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < √3 * p.1 ∧ p.2 < √3 * (1 - p.1)}`.
* For each `k : Fin n` (`t = (k + 1) / (n + 1)`), the `k`-th internal equilateral triangle has
  corners `innerVert n k i = (1 - t) • corner i + t • corner (i + 1)` (`i : Fin 3`) dividing each
  side of the outer triangle in ratio `(k + 1) : (n - k)`, and closed edges
  `innerEdge n k i = segment ℝ (innerVert n k i) (innerVert n k (i + 1))`.
* The regions formed in the equilateral triangle are the connected components of `openTri` minus
  the union of all `3n` internal-triangle edges (`complement n`), counted by
  `regionCount n := Nat.card (ConnectedComponents (complement n))`.
* "Only contain simple vertices" (`OnlySimpleIntersections n`) means no point `p : ℝ × ℝ` lies on
  three distinct edges of the `n` internal equilateral triangles (equivalently, every interior
  crossing vertex has multiplicity `2`, since each boundary division point lies on exactly `2`
  internal-triangle edges and all other boundary points lie on `0`).
* Numerical check: exact rational intersection enumeration and line-arrangement region counting in
  Python match all 53 DATA terms `n = 0..52` of A356984 (`1, 4, 13, 28, 49, 70, ..., 7798, 8113`).
-/

namespace OMA.S_oeis_a356984

/-- The three corners `(0, 0)`, `(1, 0)`, `(1/2, √3/2)` of the unit equilateral triangle. -/
noncomputable def corner : Fin 3 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (1 / 2, Real.sqrt 3 / 2)

/-- The open interior of the unit equilateral triangle. -/
def openTri : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < Real.sqrt 3 * p.1 ∧ p.2 < Real.sqrt 3 * (1 - p.1)}

/-- The `i`-th corner of the `k`-th internal equilateral triangle (`k : Fin n`, `i : Fin 3`),
dividing side `i` of the outer equilateral triangle in ratio `(k + 1) : (n - k)`. -/
noncomputable def innerVert (n : ℕ) (k : Fin n) (i : Fin 3) : ℝ × ℝ :=
  let t : ℝ := ((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  (1 - t) • corner i + t • corner (i + 1)

/-- The `i`-th closed edge of the `k`-th internal equilateral triangle. -/
def innerEdge (n : ℕ) (k : Fin n) (i : Fin 3) : Set (ℝ × ℝ) :=
  segment ℝ (innerVert n k i) (innerVert n k (i + 1))

/-- The open equilateral triangle minus the union of all `3n` internal-triangle edges. -/
def complement (n : ℕ) : Set (ℝ × ℝ) :=
  openTri \ ⋃ (e : Fin n × Fin 3), innerEdge n e.1 e.2

/-- `A356984(n)`: the number of regions (connected components) formed in the equilateral triangle
when `n` internal equilateral triangles are drawn. -/
noncomputable def regionCount (n : ℕ) : ℕ :=
  Nat.card (ConnectedComponents (complement n))

/-- The equilateral triangle cut by `n` internal equilateral triangles only contains simple
intersections: no point lies on three distinct edges of the `n` internal triangles. -/
def OnlySimpleIntersections (n : ℕ) : Prop :=
  ∀ p : ℝ × ℝ, ∀ e₁ e₂ e₃ : Fin n × Fin 3,
    e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
    ¬ (p ∈ innerEdge n e₁.1 e₁.2 ∧ p ∈ innerEdge n e₂.1 e₂.2 ∧ p ∈ innerEdge n e₃.1 e₃.2)

/-- Scott R. Shannon's conjecture (A356984, Sep 08 2022): `a(n) = 3*n^2 + 1` whenever all
intersections among the `n` internal equilateral triangles are simple, and this never occurs
when `(n + 1) mod 3 = 0` for `n > 3`. -/
theorem main :
    (∀ n : ℕ, OnlySimpleIntersections n → regionCount n = 3 * n ^ 2 + 1) ∧
    (∀ n : ℕ, 3 < n → (n + 1) % 3 = 0 → ¬ OnlySimpleIntersections n) := by
  sorry

end OMA.S_oeis_a356984
