import Mathlib

/-!
# Monotonicity of Robin's quantity along colossally abundant numbers

Source: https://mathoverflow.net/questions/395437
Credit: @petepp2

For `ε > 0` let `N(ε) = ∏_q q^{k_q(ε)}` over primes `q`, where
`k_q(ε) = ⌊ln((q^{1+ε} - 1)/(q^ε - 1)) / ln q⌋ - 1`; these are the colossally abundant numbers
(Alaoglu–Erdős). Let `s(n) = ln(σ(n) / (n ln ln n))`. The poser conjectures, from numerics, that
`ε ↦ s(N(ε))` is (weakly) decreasing on `0 < ε < 0.01`. By Robin's criterion this would imply the
Riemann hypothesis.

Only finitely many `k_q(ε)` are positive, so `N(ε)` is a finite product. We state the conjecture.
-/

namespace OMA.S_mo_395437

open ArithmeticFunction

/-- The exponent `k_q(ε)`. -/
noncomputable def kq (ε : ℝ) (q : ℕ) : ℕ :=
  (⌊Real.log (((q : ℝ) ^ (1 + ε) - 1) / ((q : ℝ) ^ ε - 1)) / Real.log q⌋ - 1).toNat

/-- The colossally abundant number `N(ε)`. -/
noncomputable def N (ε : ℝ) : ℕ := ∏ᶠ (q : ℕ) (_ : q.Prime), q ^ kq ε q

/-- `s(n) = ln(σ(n) / (n ln ln n))`. -/
noncomputable def s (n : ℕ) : ℝ := Real.log ((ArithmeticFunction.sigma 1 n : ℝ) / (n * Real.log (Real.log n)))

/-- MathOverflow 395437: `s(N(ε))` is weakly decreasing in `ε` on `(0, 0.01)`. -/
theorem main : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < 0.01 → s (N ε₂) ≤ s (N ε₁) := by
  sorry

end OMA.S_mo_395437
