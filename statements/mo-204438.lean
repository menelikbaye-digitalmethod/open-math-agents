import Mathlib

/-!
# Is the residual spectrum of every power bounded operator contained in the open unit disk?

Source: https://mathoverflow.net/questions/204438
Credit: @Aryan-Poonacha

The question quotes Kubrusly: does every power bounded operator T on a Hilbert space satisfy
σ_R(T) ⊂ {|λ| < 1}? Here T is a bounded operator on a complex Hilbert space H and power bounded
means sup_n ‖T^n‖ < ∞. The residual spectrum is Kubrusly's: the scalars λ with λI - T injective
and with range of λI - T not dense. `main` states the answer yes.
The question's follow-up (the status of the problem in the literature) is a request for
references and is not stated.
-/

namespace OMA.S_mo_204438

/-- The residual spectrum: scalars `μ` with `μ I - T` injective and with non-dense range. -/
def residualSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Set ℂ :=
  {μ | Function.Injective ⇑(μ • (1 : H →L[ℂ] H) - T) ∧
    ¬ Dense (Set.range ⇑(μ • (1 : H →L[ℂ] H) - T))}

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →L[ℂ] H), (∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C) →
      residualSpectrum T ⊆ {μ : ℂ | ‖μ‖ < 1} := by
  sorry

end OMA.S_mo_204438
