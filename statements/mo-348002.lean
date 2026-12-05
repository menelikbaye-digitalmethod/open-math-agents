import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution

namespace OMA.S_mo_348002

open MvPowerSeries

/-- For a Lagrange system fᵢ = tᵢ gᵢ(f), set to zero every variable whose
target exponent is zero. The retained series solve the lower-dimensional
Lagrange system and give the original coefficient. -/
theorem main :
    ∀ {σ τ R : Type*} [Finite τ] [CommRing R] (e : σ ↪ τ)
      (f g : τ → MvPowerSeries τ R) (h : MvPowerSeries τ R) (n : σ →₀ ℕ),
      (∀ i, constantCoeff (f i) = 0) →
      (∀ i, f i = X i * subst f (g i)) →
      let reducedF i := killCompl e (f (e i))
      let reducedG i := killCompl e (g (e i))
      (∀ i, reducedF i = X i * subst reducedF (reducedG i)) ∧
      coeff (Finsupp.embDomain e n) (subst f h) =
        coeff n (subst reducedF (killCompl e h)) := by
  sorry

end OMA.S_mo_348002
