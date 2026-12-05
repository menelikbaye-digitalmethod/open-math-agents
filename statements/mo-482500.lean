import Mathlib

/-!
# Dual of finite reflexive modules

Source: https://mathoverflow.net/questions/482500
Credit: @faddat

The question: Let `A` be a commutative ring and `M` be a finite reflexive `A`-module, i.e. the
natural map `M → (M^∨)^∨` is an isomorphism. Can we deduce that the dual `M^∨` is also finite?
(In the comments the asker confirms that `A` may be non-Noetherian.)

Formalisation choices.
* Finite means finitely generated: `Module.Finite A M`.
* The dual `M^∨` is `Module.Dual A M`, the module of `A`-linear maps `M → A`.
* The natural map `M → (M^∨)^∨` is `Module.Dual.eval A M`, sending `m` to evaluation at `m`;
  it is an isomorphism exactly when it is bijective.
* The asked claim is that `Module.Dual A M` is then finitely generated.
-/

namespace OMA.S_mo_482500

/-- The dual of a finitely generated reflexive module over a commutative ring is finitely
generated. -/
theorem main : ∀ (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M],
    Module.Finite A M → Function.Bijective (Module.Dual.eval A M) →
    Module.Finite A (Module.Dual A M) := by
  sorry

end OMA.S_mo_482500
