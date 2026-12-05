import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Is the completion of an injective local homomorphism still injective?

Source: https://mathoverflow.net/questions/250398
Credit: @yhay81

Let `R` be a 2-dimensional regular local ring with fraction field `F`, and let `A` be a
discrete valuation ring with the same fraction field `F` such that `R ⊆ A ⊆ F` (with `A ≠ F`,
which is automatic for a DVR) and `R ↪ A` is a local homomorphism (`IsLocalHom`).
Let `R̂ = AdicCompletion (maximalIdeal R) R` and `Â = AdicCompletion (maximalIdeal A) A` be
their maximal-ideal adic completions. The question asks whether the induced homomorphism
`φ : R̂ →+* Â` is necessarily injective.

Stated here directly: `φ : R̂ →+* Â` is characterized by compatibility with the quotient
projections `evalₐ _ n` at every level `n : ℕ` (namely, whenever `x ∈ R̂` agrees with `r ∈ R`
modulo `m_R^n`, `φ x ∈ Â` agrees with `algebraMap R A r` modulo `m_A^n`).

Not stated here: higher-dimensional regular local rings `dim R > 2` (the `dim R = 2` case
already settles the question negatively, matching the question's suggestion).
-/

namespace OMA.S_mo_250398

theorem main :
    ∀ (R A F : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
      [IsRegularLocalRing R] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [Field F] [Algebra R A] [IsLocalHom (algebraMap R A)]
      [Algebra R F] [IsFractionRing R F] [Algebra A F] [IsFractionRing A F]
      [IsScalarTower R A F],
      ringKrullDim R = 2 →
      ∀ (φ : AdicCompletion (IsLocalRing.maximalIdeal R) R →+*
          AdicCompletion (IsLocalRing.maximalIdeal A) A),
        (∀ (n : ℕ) (x : AdicCompletion (IsLocalRing.maximalIdeal R) R) (r : R),
          AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x = Ideal.Quotient.mk _ r →
          AdicCompletion.evalₐ (IsLocalRing.maximalIdeal A) n (φ x) =
            Ideal.Quotient.mk _ (algebraMap R A r)) →
        Function.Injective φ := by
  sorry

end OMA.S_mo_250398
