import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Resolvent of two-terminal graphs

Source: https://mathoverflow.net/questions/470654.

The two common endpoints are in the first block. For a theta graph the other
block is the direct sum of the three internal path adjacency matrices. The
formula uses only their resolvent and a two-by-two Schur complement. The
statement covers arbitrary Hermitian blocks with these two distinguished
vertices.
-/

namespace OMA.S_mo_470654

open Matrix

noncomputable def pencil {I : Type} [Fintype I] [DecidableEq I] (z : ℂ) (D : Matrix I I ℂ) :
    Matrix I I ℂ :=
  Matrix.scalar I z - D

theorem main :
    ∀ (I : Type) [Fintype I] [DecidableEq I]
      (D : Matrix I I ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
      (E : Matrix (Fin 2) I ℂ), D.IsHermitian → H.IsHermitian →
      ∀ z : ℂ, z.im ≠ 0 →
      let A := pencil z H
      let B := -E
      let C := -E.conjTranspose
      let K := pencil z D
      let P := Matrix.fromBlocks A B C K
      let S := A - B * K⁻¹ * C
      IsUnit K ∧ IsUnit S ∧
        P.det = K.det * S.det ∧
        P⁻¹ = Matrix.fromBlocks S⁻¹ (-(S⁻¹ * B * K⁻¹))
          (-(K⁻¹ * C * S⁻¹)) (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) := by
  sorry

end OMA.S_mo_470654

