import Mathlib

/-!
# Can every dynamical system be interpreted in terms of (unitary) conjugation in an operator algebra?

Source: https://mathoverflow.net/questions/338155 (Ali Taghavi, 11 August 2019).

The question asks: given a Hilbert space `H`, a compact Hausdorff space `X` with a
homeomorphism `α : X → X`, and an embedding of `C(X)` as a commutative subalgebra of `B(H)`,
must there exist an invertible (or unitary) element `T ∈ B(H)` such that
`T f T⁻¹ = f ∘ α⁻¹` for all `f ∈ C(X)`?

`main` states the negative answer: even for an isometric unital `*-algebra` embedding
`π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)`, there need not exist an invertible bounded linear operator
`T : H ≃L[ℂ] H` satisfying `T ∘ π f ∘ T⁻¹ = π (f ∘ α⁻¹)` for all `f : C(X, ℂ)`.
(Refuting the existence of any invertible `T` also rules out unitary `T`.)

Formalisation choices:
* `H` is a complex Hilbert space (`NormedAddCommGroup H`, `InnerProductSpace ℂ H`,
  `CompleteSpace H`) and `B(H)` is `H →L[ℂ] H`.
* `C(X, ℂ)` is embedded in `H →L[ℂ] H` via an isometric unital `*-algebra` homomorphism
  `π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)`.
* An invertible element of `B(H)` is `T : H ≃L[ℂ] H`, whose inverse in `B(H)` is
  `T.symm.toContinuousLinearMap`.
-/

namespace OMA.S_mo_338155

/-- The answer is NO: there exist a complex Hilbert space `H`, a compact Hausdorff space `X`,
a homeomorphism `α : X ≃ₜ X`, and an isometric unital `*-homomorphism`
`π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)` for which no `T : H ≃L[ℂ] H` satisfies
`T ∘ π f ∘ T⁻¹ = π (f ∘ α⁻¹)` for all `f : C(X, ℂ)`. -/
theorem main :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (α : X ≃ₜ X)
      (π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)),
      Isometry π →
        ∃ T : H ≃L[ℂ] H, ∀ f : C(X, ℂ),
          (T.toContinuousLinearMap.comp (π f)).comp T.symm.toContinuousLinearMap =
            π (f.comp (α.symm : C(X, X))) := by
  sorry

end OMA.S_mo_338155
