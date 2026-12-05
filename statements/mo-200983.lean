import Mathlib

/-! # Relationship between coherent toposes/coherent logic and coherent sheaves

Source: https://mathoverflow.net/questions/200983

For the scheme Spec(k) of a field, coherent sheaves are finite-dimensional
k-vector spaces and subobjects are linear subspaces. In these coordinates the
truth mono of a subobject classifier must be the inclusion of zero (the
terminal space), so its pullback along a characteristic map is the kernel.
We rule out such a classifier, hence even the elementary topos condition.
-/
namespace OMA.S_mo_200983

theorem main : ∀ (k : Type) [Field k], ¬ ∃ (Ω : Type) (_ : AddCommGroup Ω)
    (_ : Module k Ω) (_ : FiniteDimensional k Ω),
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (S : Submodule k V), ∃! χ : V →ₗ[k] Ω, χ.ker = S := by sorry

end OMA.S_mo_200983
