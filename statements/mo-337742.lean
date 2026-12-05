import Mathlib

/-!
Source: https://mathoverflow.net/questions/337742

A representation of the Lie algebra `L` over the field `F` on the finite-dimensional space `V`
is read as a Lie module `V` over `L`. Its base change `π_K` is the Lie module `K ⊗[F] V` over
the Lie algebra `K ⊗[F] L` over `K`, for an arbitrary field extension `K` of `F`. As in the question, `L` itself is not assumed
finite-dimensional and `K/F` need not be finite, algebraic or separable. A module is
completely reducible when every Lie submodule (invariant subspace) has an invariant complement,
that is, when the lattice of Lie submodules is complemented (the Lie analogue of Mathlib's
`IsSemisimpleModule`, which is `ComplementedLattice (Submodule R M)`).
-/

open TensorProduct

namespace OMA.S_mo_337742

theorem main : ∀ (F K L V : Type*) [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] [AddCommGroup V] [Module F V] [LieRingModule L V]
    [LieModule F L V] [FiniteDimensional F V],
    ComplementedLattice (LieSubmodule K (K ⊗[F] L) (K ⊗[F] V)) →
      ComplementedLattice (LieSubmodule F L V) := by sorry

end OMA.S_mo_337742
