import Mathlib

/-!
# A curious inequality (Drury, Proposition 8)

Source: https://mathoverflow.net/questions/115675
Credit: @max-otc

Let r_k > 0, and let α_k, β_k be real with |α_k| ≤ β_k ≤ π/2 for k = 1..n. Suppose
‖∑ r_k e^{i(α_k + ε_k β_k)}‖ ≤ 1 for every choice of signs ε_k = ±1.
Then ∑ r_k ≤ n sin(π/(2n)).
Conventions: n ≥ 1, indices are Fin n, the signs ε are real-valued functions taking values 1 or -1.
-/

namespace OMA.S_mo_115675

theorem main : ∀ (n : ℕ), 0 < n → ∀ (r α β : Fin n → ℝ),
    (∀ k, 0 < r k) → (∀ k, |α k| ≤ β k ∧ β k ≤ Real.pi / 2) →
    (∀ ε : Fin n → ℝ, (∀ k, ε k = 1 ∨ ε k = -1) →
      ‖∑ k, (r k : ℂ) * Complex.exp (((α k + ε k * β k : ℝ) : ℂ) * Complex.I)‖ ≤ 1) →
    ∑ k, r k ≤ (n : ℝ) * Real.sin (Real.pi / (2 * n)) := by
  sorry

end OMA.S_mo_115675
