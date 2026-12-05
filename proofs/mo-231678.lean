import OMAStatements.S_mo_231678
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  intro M N _ _ _ _ _ _ A hA0 hA1
  refine ⟨fun _ => 0, fun _ => Matrix.isHermitian_zero, fun μ _ => ?_⟩
  have hB : (A.map Complex.ofReal * blockDiagonal (fun _ : N => (1 : Matrix M M ℂ) - (μ : ℂ) • (0 : Matrix M M ℂ))) = A.map Complex.ofReal := by
    rw [smul_zero, sub_zero, show (fun _ : N => (1 : Matrix M M ℂ)) = 1 from rfl,
      blockDiagonal_one, Matrix.mul_one]
  rw [hB]
  have hmem : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => by simpa using congrFun h (Classical.arbitrary _), ?_⟩
    rw [sub_mulVec, one_mulVec]
    funext i
    have h2 : (A.map Complex.ofReal *ᵥ fun _ => (1 : ℂ)) i = 1 := by
      simp only [mulVec, dotProduct, Matrix.map_apply, mul_one]
      rw [← Complex.ofReal_sum, hA1 i, Complex.ofReal_one]
    simp [h2]
  have := le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)) => (‖k‖₊ : ENNReal)) 1 hmem
  simpa [spectralRadius] using this
