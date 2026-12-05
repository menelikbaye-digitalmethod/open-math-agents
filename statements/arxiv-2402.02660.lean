import Mathlib

namespace OMA.S_arxiv_2402_02660

/-- The constant term for the sum of k^n log k, in the form of Adamchik's formula. -/
noncomputable def nonnegativeConstant (n : ℕ) : ℝ :=
  ((harmonic n * bernoulli (n + 1) / (n + 1) : ℚ) : ℝ) -
    (deriv riemannZeta (-(n : ℂ))).re

noncomputable def stirlingRamanujan : ℤ → ℝ
  | .ofNat n => nonnegativeConstant n
  | .negSucc 0 => Real.eulerMascheroniConstant
  | .negSucc (n + 1) => (riemannZeta (n + 2 : ℂ)).re

/-- Conjecture 1 of https://arxiv.org/abs/2402.02660. -/
theorem main :
    ∀ n : ℤ, Transcendental ℚ (stirlingRamanujan n) := by
  sorry

end OMA.S_arxiv_2402_02660
