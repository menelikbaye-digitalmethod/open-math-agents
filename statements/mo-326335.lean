import Mathlib

/-! Source: https://mathoverflow.net/questions/326335 -/

namespace OMA.S_mo_326335

/-- Put q = exp(πiτ) and x = exp(2πiz). The summand at n is then q^(n²)x^n,
and the sum is over integers n from -J upwards. -/
noncomputable def truncated (J : ℕ) (z τ : ℂ) : ℂ :=
  ∑' n : ℕ, jacobiTheta₂_term ((n : ℤ) - J) z τ

noncomputable def correction (J : ℕ) (z τ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range J, jacobiTheta₂_term ((k : ℤ) - J) z τ

/-- A truncation is the partial theta series plus a finite Laurent
polynomial. Adding the truncation with x replaced by its reciprocal,
and removing the overlap, recovers the classical two-variable theta. -/
theorem main : ∀ (J : ℕ) (z τ : ℂ), 0 < τ.im →
    truncated J z τ = truncated 0 z τ + correction J z τ ∧
    truncated J z τ + truncated J (-z) τ - 1 -
        (correction J z τ + correction J (-z) τ) = jacobiTheta₂ z τ := by sorry

end OMA.S_mo_326335
