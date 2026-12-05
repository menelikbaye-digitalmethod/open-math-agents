import Mathlib

/-!
# Area enumeration below a rational diagonal

Yly asks for the number of partitions of a prescribed size whose diagram fits
below the line from `(0,0)` to `(m,n)`, and in particular for a convenient
generating function. Source: https://mathoverflow.net/questions/426999/

Read the heights of the horizontal steps of a path from right to left. They
are weakly decreasing, and the height at the left endpoint of step `i` is at
most `⌊n*i/m⌋`. Their sum is the area under the path. Zero padding gives one
row list of length `m` for each Young diagram, including the empty diagram.

The polynomial table below uses consecutive prefix sums. Each input row
requires one pass through the table indexed by the possible heights.
-/

namespace OMA.S_mo_426999

open Finset Polynomial

/-- The row lengths of a Young diagram fit the individual bounds and a top cap. -/
def Fits (bs : List ℕ) (cap : ℕ) (w : List ℕ) : Prop :=
  List.Forall₂ (· ≤ ·) w bs ∧ (cap :: w).Pairwise (· ≥ ·)

/-- The cardinality of the diagrams with exactly `x` cells. -/
noncomputable def shapeCount (bs : List ℕ) (cap x : ℕ) : ℕ :=
  {w : List ℕ | Fits bs cap w ∧ w.sum = x}.ncard

/-- Heights allowed by the rational diagonal, in decreasing order. -/
def diagonalBounds (m n : ℕ) : List ℕ :=
  (List.range m).map fun i => n * (m - (i + 1)) / m

/-- Transfer recurrence for a suffix of the row bounds. -/
noncomputable def rowPolynomial : List ℕ → ℕ → Polynomial ℕ
  | [], _ => 1
  | b :: bs, h =>
      ∑ t ∈ range (min b h + 1), X ^ t * rowPolynomial bs t

/-- One prefix-sum pass. At position `k` the supplied monomial is `X^k`. -/
noncomputable def rowPrefix (bound : ℕ) (k : ℕ) (monomial acc : Polynomial ℕ) :
    List (Polynomial ℕ) → List (Polynomial ℕ)
  | [] => []
  | v :: vs =>
      let next := acc + if k ≤ bound then monomial * v else 0
      next :: rowPrefix bound (k + 1) (monomial * X) next vs

/-- The full list of generating polynomials for caps from zero through `width`. -/
noncomputable def areaTable : List ℕ → ℕ → List (Polynomial ℕ)
  | [], width => List.replicate (width + 1) 1
  | b :: bs, width => rowPrefix b 0 1 0 (areaTable bs width)

/-- The area generating polynomial returned by the prefix-sum table. -/
noncomputable def areaPolynomial (bs : List ℕ) (cap : ℕ) : Polynomial ℕ :=
  (areaTable bs cap).getD cap 0

/-- The coefficient at the requested area counts precisely the partitions
inside the rational-diagonal Young diagram. -/
theorem main : ∀ (m n : ℕ), 0 < m → m < n → m.Coprime n → ∀ x : ℕ,
    (areaPolynomial (diagonalBounds m n) n).coeff x =
      shapeCount (diagonalBounds m n) n x := by
  sorry

end OMA.S_mo_426999
