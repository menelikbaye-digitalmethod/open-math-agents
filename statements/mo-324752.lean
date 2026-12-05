import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.LocalRing.Defs

/-!
# What is the $\operatorname{Ass}(\operatorname{Ext}^p_R(M,R))$?

Source: https://mathoverflow.net/questions/324752

The author's clarification asks whether every associated prime of `M` is an
associated prime of `Ext^p_R(M,R)`, where `R` is a commutative Noetherian local
ring, `M` is a finitely generated `R`-module, and `p` is its finite projective
dimension. The equality with the natural number `p` specifies the exact
projective dimension. We use Mathlib's canonical `R`-module structure on
`Ext` in the category of `R`-modules.
-/

namespace OMA.S_mo_324752

open CategoryTheory CategoryTheory.Abelian

universe u

theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] (p : ℕ),
      projectiveDimension (ModuleCat.of R M) = (p : WithBot ℕ∞) →
        associatedPrimes R M ⊆
          associatedPrimes R (Ext (ModuleCat.of R M) (ModuleCat.of R R) p) := by
  sorry

end OMA.S_mo_324752
