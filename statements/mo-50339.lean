import Mathlib

/-!
# Finite sums of even powers of tangents at equally spaced angles

Source: https://mathoverflow.net/questions/50339

The question lists three identities, valid for every natural number `m`, and asks whether they
are known: the sum over `k = 1, ..., m` of `tan² (π (2k - 1) / (4m))` is `m (2m - 1)`, the sum
over `k = 1, ..., m` of `tan² (π k / (2m + 1))` is `m (2m + 1)`, and the sum over
`k = 1, ..., m` of `tan⁴ (π (2k - 1) / (4m))` is `m (2m - 1) (4m² + 2m - 3) / 3`. We state all
three identities, for real tangents and every `m : ℕ` (for `m = 0` both sides are zero).
-/

namespace OMA.S_mo_50339

theorem main : ∀ m : ℕ,
    (∑ k ∈ Finset.Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2
        = (m : ℝ) * (2 * (m : ℝ) - 1)) ∧
    (∑ k ∈ Finset.Icc 1 m, Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2
        = (m : ℝ) * (2 * (m : ℝ) + 1)) ∧
    (∑ k ∈ Finset.Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 4
        = (m : ℝ) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) / 3) := by
  sorry

end OMA.S_mo_50339
