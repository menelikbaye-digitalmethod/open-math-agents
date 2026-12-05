import Mathlib

/-!
# Integrality of complex infinite series

Source: https://mathoverflow.net/questions/255343
-- Credit: @max-otc

Asked by T. Amdeberhan. Let `(a_n)_{n ∈ ℤ}` be a double-sided sequence of complex numbers with

1. `∑_{n ∈ ℤ} |n| |a_n|² < ∞`;
2. `∑_{n ∈ ℤ} a_n * conj a_{n+k} = δ₀(k)` for all `k ∈ ℤ`.

Then `∑_{n ∈ ℤ} n |a_n|²` converges to an integer. The question attributes this theorem to
Boutet de Monvel and Gabber, and asks for a proof based on basic complex analysis.

Conventions:
* `main` states the theorem. The request for an elementary proof method is not formalized.
* Condition (1) is `Summable`. It implies that `(a_n)` is square-summable, so the series in
  condition (2) converge absolutely.
* The conclusion uses `HasSum` over `ℤ` (unconditional convergence).
-/

namespace OMA.S_mo_255343

/-- If `a : ℤ → ℂ` satisfies `∑ |n| |a n|² < ∞` and `∑ a n * conj (a (n + k)) = δ₀(k)`
for every `k : ℤ`, then `∑ n |a n|²` converges to an integer. -/
theorem main : ∀ a : ℤ → ℂ,
    Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2) →
    (∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n + k)) = if k = 0 then 1 else 0) →
    ∃ m : ℤ, HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) (m : ℝ) := by
  sorry

end OMA.S_mo_255343
