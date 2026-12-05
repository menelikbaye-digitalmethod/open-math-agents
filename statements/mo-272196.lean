import Mathlib

/-!
# Projectivity descent along a faithfully flat base change for modules over finite algebras

Source: https://mathoverflow.net/questions/272196 (Homa81, 14 June 2017).
Credit: @Andyi955

Let `R` and `S` be commutative Noetherian local rings with `S` a faithfully flat `R`-algebra.
Let `Λ` be an `R`-algebra that is finitely generated as an `R`-module, and let `M` be a finitely
generated `Λ`-module. The post asks (generalizing the `m`-adic completion case stated in the first
paragraph) whether projectivity of `M ⊗[R] S` as a `Λ ⊗[R] S`-module implies projectivity of `M`
as a `Λ`-module.

## Encoding

* `R` and `S` are commutative Noetherian local rings (`CommRing`, `IsNoetherianRing`,
  `IsLocalRing`) with `[Algebra R S]` and `[Module.FaithfullyFlat R S]`.
* `Λ` is an `R`-algebra (`Ring Λ`, `Algebra R Λ`) that is finite as an `R`-module
  (`Module.Finite R Λ`).
* `M` is a finitely generated `Λ`-module (`Module Λ M`, `Module.Finite Λ M`), with the compatible
  `R`-module structure given by `[Module R M] [IsScalarTower R Λ M]`.
* `baseChangeModule R S Λ M` equips `M ⊗[R] S` with its canonical `(Λ ⊗[R] S)`-module structure
  satisfying `(a ⊗ₜ s) • (m ⊗ₜ t) = (a • m) ⊗ₜ (s * t)` on pure tensors.
* `main` states that if `M ⊗[R] S` is projective over `Λ ⊗[R] S` under `baseChangeModule`, then
  `M` is projective over `Λ`.
-/

namespace OMA.S_mo_272196

open scoped TensorProduct

/-- The canonical `R`-algebra action of `Λ ⊗[R] S` on `M ⊗[R] S`, sending `a ⊗ₜ s` to
`m ⊗ₜ t ↦ (a • m) ⊗ₜ (s * t)`. -/
def baseChangeAction (R S Λ M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M] :
    (Λ ⊗[R] S) →ₐ[R] Module.End R (M ⊗[R] S) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom R M S).comp (Algebra.lsmul R R M))
    ((Module.End.lTensorAlgHom R S M).comp (Algebra.lmul R S))
    fun _ _ => by ext; rfl

/-- The canonical `(Λ ⊗[R] S)`-module structure on `M ⊗[R] S`, characterized on pure tensors by
`(a ⊗ₜ s) • (m ⊗ₜ t) = (a • m) ⊗ₜ (s * t)`. -/
abbrev baseChangeModule (R S Λ M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M] :
    Module (Λ ⊗[R] S) (M ⊗[R] S) :=
  Module.compHom (M ⊗[R] S) (baseChangeAction R S Λ M).toRingHom

/-- **MathOverflow #272196**: If `R` and `S` are commutative Noetherian local rings with `S`
faithfully flat over `R`, `Λ` is a module-finite `R`-algebra, and `M` is a finitely generated
`Λ`-module such that `M ⊗[R] S` is projective over `Λ ⊗[R] S`, then `M` is projective over `Λ`. -/
theorem main :
    ∀ (R S Λ M : Type)
      [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
      [Algebra R S] [Module.FaithfullyFlat R S]
      [Ring Λ] [Algebra R Λ] [Module.Finite R Λ]
      [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
      [Module.Finite Λ M],
      @Module.Projective (Λ ⊗[R] S) _ (M ⊗[R] S) _ (baseChangeModule R S Λ M) →
      Module.Projective Λ M := by
  sorry

end OMA.S_mo_272196
