import Mathlib

/-!
# OEIS A362809: first part of the symmetric representation of sigma with area sigma(k)/3

Source: https://oeis.org/A362809
Credit: Sudharsan Rajendiran

A362809 lists the numbers k for which the area of the first part of the symmetric representation
of sigma(k), SRS(k), equals sigma(k)/3 and that part has width 1. The entry states the conjecture
(Hartmut F. W. Hoft): if the area of the first part of SRS(n) equals sigma(n)/3, then the first
part has width 1 (verified there for even numbers through 10^7; true for odd n).

Conventions. The cell `(i, j)`, `i, j ≥ 1`, is the unit square `[i-1, i] × [j-1, j]` of the first
quadrant. The Dyck path of `n` starts at `(0, n)` and has the segment lengths of row `n` of A237593
(row `n` of A237591 followed by its reverse), alternately horizontal (rightwards) and vertical
(downwards); `under n` is the set of cells below it. SRS(n) is the set of cells between the Dyck
paths of `n - 1` and `n`; its parts are the connected components of SRS(n) where two cells are
adjacent when they share an edge. The first part is the part containing the top-left cell `(1, n)`;
its area is its number of cells. The widths of SRS(n) are given by A249223 (alternating partial sums
of row `n` of A237048, positions `k = 1..A003056(n)`), as in the entry; the first part occupies the
positions before the first zero width, so it has width 1 iff every width `A249223(n, k)` with
`A249223(n, j) ≠ 0` for all `j ≤ k` is at most 1. The area condition is stated as
`3 * area = sigma(n)`.
-/

namespace OMA.S_oeis_a362809

/-- A003056(n): the length of row `n` of A237591, A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A235791(n, k) = ceiling((n + 1)/k - (k + 1)/2). -/
def A235791 (n k : ℕ) : ℤ := ⌈((n : ℚ) + 1) / k - ((k : ℚ) + 1) / 2⌉

/-- A237591(n, k) = A235791(n, k) - A235791(n, k + 1), for `1 ≤ k ≤ rowLen n`. -/
def A237591 (n k : ℕ) : ℕ := (A235791 n k - A235791 n (k + 1)).toNat

/-- A237593(n, p), `1 ≤ p ≤ 2 rowLen n`: row `n` of A237591 followed by its reverse. -/
def seg (n p : ℕ) : ℕ :=
  if p ≤ rowLen n then A237591 n p else A237591 n (2 * rowLen n + 1 - p)

/-- The x-coordinate of the Dyck path of `n` after its first `p` segments. -/
def px (n p : ℕ) : ℕ := ∑ q ∈ (Finset.Icc 1 p).filter (fun q => q % 2 = 1), seg n q

/-- The y-coordinate of the Dyck path of `n` after its first `p` segments. -/
def py (n p : ℕ) : ℕ := n - ∑ q ∈ (Finset.Icc 1 p).filter (fun q => q % 2 = 0), seg n q

/-- The cells under the Dyck path of `n`: cell `(i, j)` lies below the horizontal segment `p`. -/
def under (n : ℕ) : Set (ℕ × ℕ) :=
  {c | 1 ≤ c.2 ∧ ∃ p ∈ Finset.Icc 1 (2 * rowLen n),
    p % 2 = 1 ∧ px n (p - 1) < c.1 ∧ c.1 ≤ px n p ∧ c.2 ≤ py n p}

/-- The cells of the symmetric representation of sigma(n): between the Dyck paths of n-1 and n. -/
def srs (n : ℕ) : Set (ℕ × ℕ) := under n \ under (n - 1)

/-- Edge adjacency of cells. -/
def grid : SimpleGraph (ℕ × ℕ) :=
  SimpleGraph.fromRel fun c d => (c.1 = d.1 ∧ c.2 + 1 = d.2) ∨ (c.2 = d.2 ∧ c.1 + 1 = d.1)

/-- The adjacency graph on the cells of SRS(n). -/
def srsGraph (n : ℕ) : SimpleGraph (srs n) := SimpleGraph.induce (srs n) grid

/-- The first part of SRS(n): the cells connected to the top-left cell (1, n). -/
def firstPart (n : ℕ) : Set (ℕ × ℕ) :=
  {c | ∃ (hc : c ∈ srs n) (h1 : ((1, n) : ℕ × ℕ) ∈ srs n),
    (srsGraph n).Reachable ⟨(1, n), h1⟩ ⟨c, hc⟩}

/-- A237048(n, j). -/
def A237048 (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0) else (if j ∣ n - j / 2 then 1 else 0)

/-- A249223(n, k): the width of SRS(n) at position k (alternating partial sums of A237048). -/
def A249223 (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

theorem main : ∀ n : ℕ, 1 ≤ n → 3 * (firstPart n).ncard = ArithmeticFunction.sigma 1 n →
    ∀ k ∈ Finset.Icc 1 (rowLen n), (∀ j ∈ Finset.Icc 1 k, A249223 n j ≠ 0) → A249223 n k ≤ 1 := by
  sorry

end OMA.S_oeis_a362809
