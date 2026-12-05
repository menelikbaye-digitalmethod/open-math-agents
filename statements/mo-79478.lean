import Mathlib

/-! # Latent State and Parameter Learning in Kalman Filter
Source: https://mathoverflow.net/questions/79478 -/

namespace OMA.S_mo_79478

/-- Pathwise form of the scale ambiguity. The process innovations are indexed by
 the transition they drive, from time `t` to `t+1`. -/
theorem main :
    ∀ (Ω : Type) (n : ℕ) (β : ℝ) (H : Fin n → ℝ)
      (q : ℝ) (_ : 0 < q) (X U : ℕ → Ω → ℝ)
      (V : ℕ → Ω → Fin n → ℝ)
      (_ : ∀ t ω, X (t+1) ω = β * X t ω + U t ω)
      (c : ℝ) (_ : c ≠ 0),
      (∀ t ω, c * X (t+1) ω = β * (c * X t ω) + c * U t ω) ∧
      (∀ t ω i, (H i / c) * (c * X t ω) + V t ω i = H i * X t ω + V t ω i) ∧
      0 < c^2 * q ∧ (c^2 ≠ 1 → c^2 * q ≠ q) := by sorry

end OMA.S_mo_79478
