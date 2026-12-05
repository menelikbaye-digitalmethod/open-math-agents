import Mathlib

/-!
# Schrödinger representation of the Heisenberg group

Source: https://mathoverflow.net/questions/446414
Credit: @Aryan-Poonacha

The question asks: Why do we have
$\Pi_{\lambda}(X_j)\phi(\xi)=-i\lambda \xi_j\phi(\xi)$?
There are no other asks. Along the flow of $X_j$ from the identity,
$y=0$, the central coordinate stays zero, and $x=s e_j$. Thus the
displayed representation multiplies by $\exp(i\lambda s\xi_j)$.
The derivative is in the real time parameter in complex L² with
Lebesgue measure. The equality is proposed wherever this derivative exists.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/

open MeasureTheory

namespace OMA.S_mo_446414

theorem main :
    ∀ (n : ℕ) (j : Fin n) (lam : ℝ),
      let μ : Measure (Fin n → ℝ) := volume
      ∀ (φ : Lp ℂ 2 μ) (u : ℝ → Lp ℂ 2 μ) (v : Lp ℂ 2 μ),
        (∀ s : ℝ, ∀ᵐ ξ ∂μ, u s ξ =
          Complex.exp (Complex.I * (lam : ℂ) * (s : ℂ) * (ξ j : ℂ)) * φ ξ) →
        HasDerivAt u v 0 →
        ∀ᵐ ξ ∂μ, v ξ = -Complex.I * (lam : ℂ) * (ξ j : ℂ) * φ ξ := by
  sorry

end OMA.S_mo_446414
