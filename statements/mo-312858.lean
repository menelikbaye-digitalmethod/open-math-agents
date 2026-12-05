import Mathlib

/-!
# Berman's minmax problem for `2 × 2` minors and regular polygons

Source: https://mathoverflow.net/questions/312858
Credit: @jarrettbranch

For a real `n × 2` matrix `X` with rows `x_i`, let `Δ_{ij} = det(x_i, x_j)` and
`E(X) = max_{i<j} |Δ_{ij}| / min_{i<j} |Δ_{ij}|`. S. D. Berman asked for the minimizer of `E`. With
`C` the matrix of the first `n` vertices `c_1, …, c_n` of a regular `2n`-gon centered at `0`, the
question asks: *Is it true that `C` minimizes `E(X)`?* (proved by the asker for `n = 4, 5`).

Conventions:
* `C` has rows `(cos(πi/n), sin(πi/n))`, `i < n` (rotation and scaling do not change `E`); then
  `Δ_{ij} = sin(π(j-i)/n)` and `E(C) = sin(π⌊n/2⌋/n) / sin(π/n)`.
* To avoid dividing by a vanishing minor, `E(X) ≥ E(C)` is stated as: some pair `i < j` and some
  pair `k < l` have `sin(π⌊n/2⌋/n) |Δ_{kl}| ≤ sin(π/n) |Δ_{ij}|` (if a minor vanishes this is
  trivial, as `E(X) = ∞`).
* `main` states the affirmative answer for all `n ≥ 2`.
-/

namespace OMA.S_mo_312858

/-- The minor `Δ_{ij}`. -/
def Δ {n : ℕ} (X : Fin n → ℝ × ℝ) (i j : Fin n) : ℝ := (X i).1 * (X j).2 - (X i).2 * (X j).1

/-- The question of mo-312858, in the affirmative. -/
theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ X : Fin n → ℝ × ℝ, ∃ i j k l : Fin n, i < j ∧ k < l ∧
    Real.sin (Real.pi * (n / 2 : ℕ) / n) * |Δ X k l| ≤ Real.sin (Real.pi / n) * |Δ X i j| := by
  sorry

end OMA.S_mo_312858
