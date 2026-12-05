import Mathlib

/-!
# Bases witnessing orthogonality of maps

Source: Vectornaut, https://mathoverflow.net/questions/139567, CC BY-SA 3.0.

The question asks whether two Hilbert–Schmidt orthogonal maps between
finite-dimensional complex inner-product spaces admit orthonormal bases
of source and target in which their matrices have disjoint supports.
Choosing initial orthonormal bases identifies the maps with arbitrary
rectangular complex matrices. Left and right multiplication by unitary
matrices parametrizes all changes of those bases.
-/

namespace OMA.S_mo_139567

theorem main :
    ∀ (m n : ℕ) (L M : Matrix (Fin m) (Fin n) ℂ),
      (L.conjTranspose * M).trace = 0 →
      ∃ (U : Matrix.unitaryGroup (Fin m) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ),
        ∀ i j, (U.val * L * V.val) i j = 0 ∨
          (U.val * M * V.val) i j = 0 := by
  sorry

end OMA.S_mo_139567
