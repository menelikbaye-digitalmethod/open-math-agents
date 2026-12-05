import Mathlib

/-!
# Completion of a finitely generated module over a non-Noetherian ring

Source: https://mathoverflow.net/questions/294239 (Justin Campbell, 2 March 2018).

Let `A` be a commutative ring with unity and fix `f ∈ A`. Any `A`-module `M` has its `f`-adic
completion `M̂ = lim M / f^n M` (`AdicCompletion (Ideal.span {f}) M`), and there is a canonical
`Â`-linear map `Â ⊗_A M → M̂` (`AdicCompletion.ofTensorProduct (Ideal.span {f}) M`), which is
always surjective when `M` is finitely generated and an isomorphism when `A` is Noetherian.
The question asks whether `Â ⊗_A I → Î` must be an isomorphism whenever `I` is a finitely
generated ideal in an integral domain `A`.

`main` states the negative answer: even for a nonzero element `f` and a finitely generated ideal
`I` of an integral domain `A`, the canonical map `Â ⊗_A I → Î` need not be bijective.

Formalisation choices:
* `A` is a commutative integral domain (`[CommRing A] [IsDomain A]`), `f : A` satisfies `f ≠ 0`,
  and `I : Ideal A` satisfies `I.FG`.
* The `f`-adic completion of an `A`-module `M` is `AdicCompletion (Ideal.span {f}) M`, and the
  canonical map `Â ⊗_A I →ₗ[Â] Î` is Mathlib's `AdicCompletion.ofTensorProduct (Ideal.span {f}) I`.
-/

namespace OMA.S_mo_294239

/-- The answer is NO: there exist an integral domain `A`, a nonzero element `f : A`, and a
finitely generated ideal `I : Ideal A` such that the canonical map
`AdicCompletion (Ideal.span {f}) A ⊗[A] I →ₗ[AdicCompletion (Ideal.span {f}) A] AdicCompletion (Ideal.span {f}) I`
is not bijective. -/
theorem main :
    ¬ ∀ (A : Type) [CommRing A] [IsDomain A] (f : A) (I : Ideal A),
      f ≠ 0 → I.FG →
        Function.Bijective (AdicCompletion.ofTensorProduct (Ideal.span {f}) I) := by
  sorry

end OMA.S_mo_294239
