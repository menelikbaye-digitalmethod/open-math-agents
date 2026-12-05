import Mathlib

/-!
# A generalization of toric varieties

Source: https://mathoverflow.net/questions/325927

The ask stated here, in the words of the question: Let `M` be a monoid with cancelation whose
groupification is `ℤ^d` (`d` finite). Even without assuming a finite generation of `M`, it seems to
me that (a) `X = Spec ℂM` contains the algebraic torus `T = (ℂ^*)^d`, (b) `X` is the Zariski closure
of `T`, and (c) `T`'s action on itself extends to one on `X`. Am I wrong?

Answer stated here: the asker is not wrong; (a), (b) and (c) all hold.

How the statement reads the question.
* `M` is commutative, since the question takes the spectrum of `ℂM`. A commutative monoid with
  cancellation embeds in its groupification and generates it as a group. So `M` is taken as a
  submonoid of `ℤ^d` (written multiplicatively as `Lat d`) whose generated subgroup is everything.
  No finite generation is assumed.
* `T` is the spectrum of the group algebra `ℂ[ℤ^d]` (the Laurent polynomial ring in `d` variables),
  and `T → X` is induced by the inclusion `incl M : ℂ[M] → ℂ[ℤ^d]` of monoid algebras.
* (a) says that `T → X` is an open immersion of schemes.
* (b) says that the image of `T` is dense in the Zariski topology of `X`.
* (c) The group law of `T` is the comultiplication of the group algebra, which sends a monomial `g`
  to `g ⊗ g`, and its unit is the counit, which sends every monomial to `1`. An action
  `T × X → X` is a `ℂ`-algebra map `ρ : ℂ[M] → ℂ[ℤ^d] ⊗ ℂ[M]`. The three equations say, in this
  order: `ρ` is compatible with the group law (associativity of the action), the unit of `T` acts
  as the identity, and on `T` inside `X` the action is the multiplication of `T`.

Left out: the second question, whether this generalised notion of toric variety is considered in
the literature.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer and
the proof given for this statement are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_325927

open AlgebraicGeometry TensorProduct

/-- The lattice `ℤ^d`, written multiplicatively. -/
abbrev Lat (d : ℕ) : Type := Multiplicative (Fin d → ℤ)

/-- The inclusion of monoid algebras `ℂ[M] → ℂ[ℤ^d]`. -/
noncomputable abbrev incl {d : ℕ} (M : Submonoid (Lat d)) :
    MonoidAlgebra ℂ M →ₐ[ℂ] MonoidAlgebra ℂ (Lat d) :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ M.subtype

theorem main : ∀ (d : ℕ) (M : Submonoid (Lat d)),
    Subgroup.closure (M : Set (Lat d)) = ⊤ →
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (incl M).toRingHom)) ∧
    DenseRange (PrimeSpectrum.comap (incl M).toRingHom) ∧
    ∃ ρ : MonoidAlgebra ℂ M →ₐ[ℂ] MonoidAlgebra ℂ (Lat d) ⊗[ℂ] MonoidAlgebra ℂ M,
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℂ (MonoidAlgebra ℂ (Lat d)))
          (AlgHom.id ℂ (MonoidAlgebra ℂ M))).comp ρ =
        ((Algebra.TensorProduct.assoc ℂ ℂ ℂ (MonoidAlgebra ℂ (Lat d)) (MonoidAlgebra ℂ (Lat d))
          (MonoidAlgebra ℂ M)).symm : _ →ₐ[ℂ] _).comp
          ((Algebra.TensorProduct.map (AlgHom.id ℂ (MonoidAlgebra ℂ (Lat d))) ρ).comp ρ) ∧
      ((Algebra.TensorProduct.lid ℂ (MonoidAlgebra ℂ M) : _ →ₐ[ℂ] _).comp
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℂ (MonoidAlgebra ℂ (Lat d)))
            (AlgHom.id ℂ (MonoidAlgebra ℂ M)))).comp ρ = AlgHom.id ℂ (MonoidAlgebra ℂ M) ∧
      (Algebra.TensorProduct.map (AlgHom.id ℂ (MonoidAlgebra ℂ (Lat d))) (incl M)).comp ρ =
        (Bialgebra.comulAlgHom ℂ (MonoidAlgebra ℂ (Lat d))).comp (incl M) := by
  sorry

end OMA.S_mo_325927
