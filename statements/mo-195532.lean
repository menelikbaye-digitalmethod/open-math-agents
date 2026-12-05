import Mathlib

/-! # Showing left module actions are highly structured
Source: https://mathoverflow.net/questions/195532

A necessary consequence of the proposed assertion, in the ordinary symmetric
monoidal category of abelian groups. Take the commutative ring object R = Z
and the underlying additive group M = Z. If every bare action map extended
to an LM algebra with that action, it would satisfy the unit identity below.
Disproving this necessary consequence disproves the proposed assertion;
no higher coherence can repair a failure of the unit identity.
-/
namespace OMA.S_mo_195532

theorem main :
    ∀ f : TensorProduct ℤ ℤ ℤ →ₗ[ℤ] ℤ,
      ∀ m : ℤ, f (TensorProduct.tmul ℤ 1 m) = m := by
  sorry

end OMA.S_mo_195532
