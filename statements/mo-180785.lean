import Mathlib

/-!
# Gorensteinification of a one-dimensional reduced local ring

Source: https://mathoverflow.net/questions/180785
-- Credit: @max-otc

The question: "Is there such thing as the Gorensteinification of a one-dimensional local
ring? That is, given `A` local, reduced and one-dimensional, is there a finite extension
`A → B` where `B` is Gorenstein?"

Claim (the affirmative answer): for every reduced local ring `A` of Krull dimension one,
there is a finite ring extension `A → B` with `B` Gorenstein.

Conventions:
* A "local ring" is taken to be Noetherian, as is customary in this context.
* A "finite extension" `A → B` is an injective homomorphism of commutative rings which
  makes `B` a finitely generated `A`-module.
* `B` need not be local, so "Gorenstein" is meant in the usual global sense: `B` is
  Noetherian and, for every maximal ideal `p` of `B`, the local ring `B_p` has finite
  injective dimension as a module over itself.
* No further conditions (such as `B` being reduced, local or birational over `A`) are
  imposed, since the source does not ask for them.
-/

namespace OMA.S_mo_180785

universe u

/-- A commutative ring `R` is Gorenstein if it is Noetherian and each localization of `R`
at a maximal ideal has finite injective dimension over itself. -/
def IsGorenstein (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (p : Ideal R) [p.IsMaximal],
      ∃ n : ℕ, CategoryTheory.HasInjectiveDimensionLE
        (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) n

theorem main :
    ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsReduced A],
      ringKrullDim A = 1 →
        ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B),
          Function.Injective (algebraMap A B) ∧ Module.Finite A B ∧ IsGorenstein B := by
  sorry

end OMA.S_mo_180785
