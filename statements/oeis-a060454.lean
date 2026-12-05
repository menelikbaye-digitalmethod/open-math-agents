import Mathlib

/-!
# OEIS A060454: lattice points near the segment to the point (1, 4, 9, ..., n²)

Source: https://oeis.org/A060454

OEIS name: Consider the line segment in R^n from the origin to the point v = (1,4,9,...,n^2);
let d = squared distance to this line from the closest point of Z^n (excluding the endpoints).
Sequence gives d times v.v.

The entry's comments: v.v is given by A000538(n). Officially these are just conjectures so far.
The entry's formula: For n<=37, a(n) = A060452(n); for n >= 38, a(n) = A000538(n-1).

Stated here: both clauses of the formula (the comment `v.v = A000538(n)` holds by definition).
`A060452(n) = (v·v)(x·x) - (v·x)²` where `x = (0,1,2,4,6,...)` is the first `n` terms of A002620,
i.e. `x_k = ⌊k²/4⌋` for `k = 1, …, n`; `A000538(m) = 0⁴ + 1⁴ + ⋯ + m⁴`.

Index range: the data 1, 6, 38, 107, ... begins with `a(2) = 1` (for `v = (1, 4)` the nearest
non-endpoint lattice point is `(0, 1)`, giving `d · (v·v) = 1`); the listed offset 0 does not
match the data, while with `a(2)` first the 37th term is `A000538(37) = a(38)` as the second clause
says. So the first clause is stated for `2 ≤ n ≤ 37`, the indices of its data terms.

Reading (as for the proved sibling A059804): `d` is the least squared Euclidean distance from a
point of `ℤⁿ` other than `0` and `v` to the closed segment `[0, v]`.
-/

namespace OMA.S_oeis_a060454

/-- The point `v = (1, 4, 9, …, n²)`. -/
noncomputable def v (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => (((i : ℕ) : ℝ) + 1) ^ 2

/-- The integer point `x` as a point of `ℝⁿ`. -/
noncomputable def pt {n : ℕ} (x : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => (x i : ℝ)

/-- `d`: least squared distance from a non-endpoint lattice point to the segment `[0, v]`. -/
noncomputable def d (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℤ, pt x ≠ 0 ∧ pt x ≠ v n ∧
    r = Metric.infDist (pt x) (segment ℝ 0 (v n)) ^ 2}

/-- A060452: `(v·v)(x·x) - (v·x)²` with `v_k = k²` and `x_k = ⌊k²/4⌋`, `k = 1, …, n`. -/
def A060452 (n : ℕ) : ℤ :=
  (∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 4) * (∑ k ∈ Finset.Icc 1 n, ((k ^ 2 / 4 : ℕ) : ℤ) ^ 2) -
    (∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 2 * ((k ^ 2 / 4 : ℕ) : ℤ)) ^ 2

/-- For `2 ≤ n ≤ 37`, `d · (v·v) = A060452(n)`; for `n ≥ 38`, `d · (v·v) = A000538(n-1)`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → n ≤ 37 → d n * ‖v n‖ ^ 2 = (A060452 n : ℝ)) ∧
    (∀ n : ℕ, 38 ≤ n → d n * ‖v n‖ ^ 2 = ∑ k ∈ Finset.range n, (k : ℝ) ^ 4) := by
  sorry

end OMA.S_oeis_a060454
