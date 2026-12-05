import Mathlib

/-!
# Uniform bound on a family of hypergeometric functions

Source: https://mathoverflow.net/questions/394633
Credit: Sudharsan Rajendiran

Fix a complex number `a` with real part `1/2` and nonzero imaginary part. For `n : ℤ`,
`k : ℕ` and `0 < t < 1` put
`A n k t = t^(k/2) / k! * (a+n)_k * ₂F₁(a - n, a + n + k; 1 + k; t)`,
where `(x)_k` is the rising factorial (Pochhammer symbol) and `₂F₁` is the Gauss
hypergeometric function. The asker wants to show (stated as the problem to be solved)
that there are `0 < t₀ < 1` and `C > 0` with `|A n k t| ≤ C` for all `t₀ < t < 1`, all
`n : ℤ` and all `k : ℕ`.

Conventions: `₂F₁` is Mathlib's `ordinaryHypergeometric` (the sum of the power series,
which converges for `|t| < 1`); `t^(k/2)` is written `(Real.sqrt t)^k`.
-/

namespace OMA.S_mo_394633

open Nat

/-- The function `A^a_{n,k}(t)` of the question. -/
noncomputable def A (a : ℂ) (n : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  ((Real.sqrt t : ℂ) ^ k / (k ! : ℂ)) * (ascPochhammer ℂ k).eval (a + n) *
    ordinaryHypergeometric (a - n) (a + n + k) (1 + k) (t : ℂ)

theorem main :
    ∀ a : ℂ, a.re = 1 / 2 → a.im ≠ 0 →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, t₀ < t → t < 1 → ∀ n : ℤ, ∀ k : ℕ, ‖A a n k t‖ ≤ C := by
  sorry

end OMA.S_mo_394633
