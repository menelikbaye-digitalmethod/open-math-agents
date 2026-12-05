import Mathlib.Algebra.Group.Submonoid.Operations

namespace OMA.S_mo_168967

/-- The group-style splitting conclusion for monoids, with the kernel interpreted
as the identity fiber: does a monoid homomorphism with a homomorphic section have
an underlying set in bijection with the product of its kernel and its target?

This is the direct analogue discussed in the comments to MathOverflow 168967.
A semidirect-product decomposition would imply this underlying-set conclusion.
It does not assert that more general analogues using categorical kernels or
wreath products are impossible.

Source: https://mathoverflow.net/questions/168967/splitting-lemma-for-semigroups-or-monoids
-/
theorem main :
    ∀ (M N : Type) [Monoid M] [Monoid N] (p : M →* N) (s : N →* M),
      p.comp s = MonoidHom.id N → Nonempty (M ≃ (MonoidHom.mker p × N)) := by
  sorry

end OMA.S_mo_168967
