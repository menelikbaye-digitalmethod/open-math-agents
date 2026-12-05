import Mathlib

/-!
# Eight invariant tensors in the adjoint tensor cube

Source: https://mathoverflow.net/questions/321209
Credit: @harryxo

Hauke Reddmann asks for a nonsemisimple Lie algebra whose third tensor
power of the adjoint representation has an eight-dimensional invariant
subspace.

Formalization notes:
* The question asks for an example and specifies no ground field. The
  example is sought among finite-dimensional complex Lie algebras.
* The adjoint representation is the Lie algebra acting on itself by the
  bracket. Mathlib equips the tensor cube with the diagonal Lie action.
* `LieModule.maxTrivSubmodule` consists of tensors killed by every element
  of the Lie algebra. Its complex dimension is the requested `d₃`.
* The statement concerns the final existence question about `d₃ = 8`.
-/

open scoped TensorProduct

namespace OMA.S_mo_321209

theorem main :
    ∃ (L : Type) (lieRing : LieRing L),
      letI : LieRing L := lieRing
      ∃ lieAlgebra : LieAlgebra ℂ L,
        letI : LieAlgebra ℂ L := lieAlgebra
        Module.Finite ℂ L ∧ ¬ LieAlgebra.IsSemisimple ℂ L ∧
          Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ L (L ⊗[ℂ] (L ⊗[ℂ] L))) = 8 := by
  sorry

end OMA.S_mo_321209
