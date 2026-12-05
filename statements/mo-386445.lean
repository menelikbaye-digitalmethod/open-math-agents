import Mathlib

/-!
# Inequality for functions on [0, infinity)

Source: https://mathoverflow.net/questions/386445
Credit: @JeremyDevs

Question (MathOverflow 386445, 2021). Let `0 < q < 1` and `φ(q; x) = ∏_{j=0}^∞ (1 + q^j x)`,
`x ≥ 0`. Consider the functions
`l_k(x; q) := q^{k(k-1)/2} x^k / ((1-q)(1-q^2)⋯(1-q^k) φ(q; x))`, `k ∈ ℕ`. Is it true that, for
all `2 ≤ m ∈ ℕ` and all `x ≥ 0`, the inequalities `l_{mk}(x; q) ≤ l_k(x; q^m)` hold?

`main` states the expected affirmative answer.

Conventions:
* The infinite product is `∏' j : ℕ, (1 + q ^ j * x)`.
* `q^{k(k-1)/2}` is written with the natural-number exponent `k * (k - 1) / 2` (an exact
  division); `k ∈ ℕ` is read as `k ≥ 1`.
-/

namespace OMA.S_mo_386445

/-- `φ(q; x) = ∏_{j ≥ 0} (1 + q^j x)`. -/
noncomputable def φ (q x : ℝ) : ℝ := ∏' j : ℕ, (1 + q ^ j * x)

/-- `l_k(x; q) = q^{k(k-1)/2} x^k / ((1-q)(1-q^2)⋯(1-q^k) φ(q; x))`. -/
noncomputable def l (k : ℕ) (x q : ℝ) : ℝ :=
  q ^ (k * (k - 1) / 2) * x ^ k / ((∏ i ∈ Finset.Icc 1 k, (1 - q ^ i)) * φ q x)

/-- `l_{mk}(x; q) ≤ l_k(x; q^m)` for `0 < q < 1`, `m ≥ 2`, `k ≥ 1`, `x ≥ 0`. -/
theorem main : ∀ (q : ℝ) (m k : ℕ) (x : ℝ), 0 < q → q < 1 → 2 ≤ m → 1 ≤ k → 0 ≤ x →
    l (m * k) x q ≤ l k x (q ^ m) := by
  sorry

end OMA.S_mo_386445
