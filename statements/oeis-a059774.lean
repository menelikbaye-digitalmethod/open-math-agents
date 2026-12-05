import Mathlib

/-!
# OEIS A059774: lattice points near the segment to the point (1, 2, ..., n)

Source: https://oeis.org/A059774

OEIS name: Consider the line segment in R^n from the origin to the point P=(1,2,3,...,n); let
d = squared distance to this line from the closest point of Z^n (excluding the endpoints).
Sequence gives d times P.P.

The entry's comments: P.P is given by A000330(n). For n >= 10, a(n) = A000330(n-1).
Officially these are just conjectures so far.

The first sentence holds by definition (`P.P = 1² + ⋯ + n²`); the conjecture stated here is the
second one: for `n ≥ 10`, `d · (P·P) = A000330(n-1) = 1² + 2² + ⋯ + (n-1)²`.

Reading (as for the proved sibling A059804): `d` is the least squared Euclidean distance from a
point of `ℤⁿ` other than `0` and `P` to the closed segment `[0, P]`.
-/

namespace OMA.S_oeis_a059774

/-- The point `P = (1, 2, …, n)`. -/
noncomputable def P (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => ((i : ℕ) : ℝ) + 1

/-- The integer point `x` as a point of `ℝⁿ`. -/
noncomputable def pt {n : ℕ} (x : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => (x i : ℝ)

/-- `d`: least squared distance from a non-endpoint lattice point to the segment `[0, P]`. -/
noncomputable def d (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℤ, pt x ≠ 0 ∧ pt x ≠ P n ∧
    r = Metric.infDist (pt x) (segment ℝ 0 (P n)) ^ 2}

/-- For `n ≥ 10`, `d · (P·P)` is `A000330(n-1)`, the sum of the squares of `1, …, n-1`. -/
theorem main : ∀ n : ℕ, 10 ≤ n →
    d n * ‖P n‖ ^ 2 = ∑ i ∈ Finset.range (n - 1), ((i : ℝ) + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a059774
