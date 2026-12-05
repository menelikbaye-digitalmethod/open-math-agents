import Mathlib

/-!
# Convergence of the series $\sum_{n=1}^\infty \frac{(2+\sin n)^n}{3^n n^a}$ for $a\in(0,1)$

Source: https://mathoverflow.net/questions/409550
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_409550

/-- The `n`-th term of the weighted sinusoidal series, indexed from `n = 1`. -/
noncomputable def term (a : ℝ) (n : ℕ) : ℝ :=
  (2 + Real.sin (n + 1)) ^ (n + 1) /
    ((3 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ a)

theorem main :
    ∀ a : ℝ, 0 < a → a < 1 →
      (Summable (term a) ↔ (1 / 2 : ℝ) < a) := by
  sorry

end OMA.S_mo_409550
