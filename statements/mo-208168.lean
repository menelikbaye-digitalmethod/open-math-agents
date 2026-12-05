import Mathlib

namespace OMA.S_mo_208168

/-- Source: https://mathoverflow.net/questions/208168
Every additively separable function f(x)=Σ h_p(x_p), with uniformly Lipschitz
one-variable summands, has a representation of the stated Kolmogorov form in
which all outer functions are 1-Lipschitz and all inner functions retain the
same Lipschitz bound. The general nonseparable case is not addressed. -/
theorem main : ∀ (n : ℕ) (L : NNReal) (h : Fin n → ℝ → ℝ),
    (∀ p, LipschitzWith L (h p)) →
    ∃ (Φ : Fin (2*n+1) → ℝ → ℝ) (ψ : Fin (2*n+1) → Fin n → ℝ → ℝ),
      (∀ q, LipschitzWith 1 (Φ q)) ∧ (∀ q p, LipschitzWith L (ψ q p)) ∧
      (∀ x : Fin n → ℝ, (∑ q, Φ q (∑ p, ψ q p (x p))) = ∑ p, h p (x p)) := by
  sorry

end OMA.S_mo_208168