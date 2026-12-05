import Mathlib

/-!
# Determinants of falling factorials against the Vandermonde product
Write (x)_k = x(x-1)...(x-k+1) for the falling factorial. The question states the two
determinant evaluations
det[((x_i)_{2j-1} - (-x_i)_{2j-1}) / x_i] = 2^n prod_{i<j} (x_j^2 - x_i^2) and
det[((x_i)_{2j} - (-x_i)_{2j}) / x_i] = (-1)^n (2n)! prod_{i<j} (x_j^2 - x_i^2)
(i, j = 1..n) and asks for a conceptual reason. This file formalizes both evaluations
over the rationals (with all x_i nonzero) for the special cases n = 1, 2, 3 only.

Source: https://mathoverflow.net/questions/271217
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_271217

/-- `ffd k x = ((x)_k - (-x)_k) / x` with `(x)_k` the falling factorial. -/
noncomputable def ffd (k : ℕ) (x : ℚ) : ℚ :=
  ((descPochhammer ℚ k).eval x - (descPochhammer ℚ k).eval (-x)) / x

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ x : Fin n → ℚ, (∀ i, x i ≠ 0) →
    (Matrix.of (fun (i j : Fin n) => ffd (2 * (j : ℕ) + 1) (x i))).det
      = 2 ^ n * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x j) ^ 2 - (x i) ^ 2) ∧
    (Matrix.of (fun (i j : Fin n) => ffd (2 * (j : ℕ) + 2) (x i))).det
      = (-1) ^ n * ((2 * n).factorial : ℚ) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x j) ^ 2 - (x i) ^ 2) := by sorry

end OMA.S_mo_271217
