import Mathlib

/-!
# MathOverflow 436248

Source: https://mathoverflow.net/questions/436248

Let `R` be a (possibly noncommutative) noetherian ring. Does every
indecomposable injective right `R`-module appear as a direct summand
of a term in the minimal injective resolution of the right regular
module `R_R`? This is known when `R` is commutative noetherian; for
Artin algebras it is the Generalized Nakayama Conjecture.

A monomorphism is essential if any further morphism that remains a
monomorphism after precomposition is itself a monomorphism. A
(cochain) injective resolution is minimal when the structure map
`R_R → I⁰` and the kernels of all differentials `Iⁿ → Iⁿ⁺¹` are
essential monomorphisms.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_436248

universe u

/-- A monomorphism `f` is essential if `g` is a monomorphism whenever
`f ≫ g` is. -/
def IsEssentialMono {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Mono f ∧ ∀ {Z : C} (g : Y ⟶ Z), Mono (f ≫ g) → Mono g

/-- An injective resolution is minimal if the map from the resolved
object into `I⁰`, and the kernel of each subsequent differential, is
an essential monomorphism. -/
def IsMinimalInjectiveResolution {C : Type*} [Category C] [Abelian C]
    {Z : C} (I : InjectiveResolution Z) : Prop :=
  IsEssentialMono (I.ι.f 0) ∧
    ∀ n : ℕ, IsEssentialMono (kernel.ι (I.cocomplex.d n (n + 1)))

/-- For a right noetherian ring `R`, does every indecomposable injective
right `R`-module appear as a direct summand of some term of a minimal
injective resolution of `R_R`? -/
theorem main :
    ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
      [EnoughInjectives (ModuleCat.{u} Rᵐᵒᵖ)]
      (I : InjectiveResolution (ModuleCat.of Rᵐᵒᵖ R)),
      IsMinimalInjectiveResolution I →
        ∀ (M : ModuleCat.{u} Rᵐᵒᵖ),
          Injective M →
            Indecomposable M →
              ∃ (n : ℕ) (f : M ⟶ I.cocomplex.X n), IsSplitMono f := by
  sorry

end OMA.S_mo_436248
