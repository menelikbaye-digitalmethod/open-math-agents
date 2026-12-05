import OMAStatements.S_mo_188769
import Mathlib

open Matrix in
theorem OMA.aux_det :
    (fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)
      (-1 : Matrix (Fin 3) (Fin 3) ℂ) (0 : Matrix (Fin 3) (Fin 3) ℂ)).det = 1 := by
  have h : fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)
      (-1 : Matrix (Fin 3) (Fin 3) ℂ) (0 : Matrix (Fin 3) (Fin 3) ℂ)
      = fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)
        * fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) (0 : Matrix (Fin 3) (Fin 3) ℂ)
          (-1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)
        * fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_188769.main := by
  constructor
  · obtain ⟨a, ha⟩ : ∃ a : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ,
        (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)
          = fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ)
            (-1 : Matrix (Fin 3) (Fin 3) ℂ) (0 : Matrix (Fin 3) (Fin 3) ℂ) :=
      ⟨⟨_, OMA.aux_det⟩, rfl⟩
    refine ⟨a, ?_⟩
    have h1 : (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) * OMA.S_mo_188769.drho OMA.S_mo_188769.D1
        = OMA.S_mo_188769.drho OMA.S_mo_188769.D2 * (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) := by
      have e1 : (-OMA.S_mo_188769.D1ᵀ) = OMA.S_mo_188769.D2 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_188769.D1, OMA.S_mo_188769.D2]
      have e2 : (-OMA.S_mo_188769.D1) = OMA.S_mo_188769.D2ᵀ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_188769.D1, OMA.S_mo_188769.D2]
      rw [ha]
      simp only [OMA.S_mo_188769.drho, fromBlocks_multiply]
      simp [e1, e2]
    have h2 : (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)
        * ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) :
            Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [h1, Matrix.mul_assoc, h2, Matrix.mul_one]
  · rintro ⟨b, hb⟩
    simp only [OMA.S_mo_188769.rho, OMA.S_mo_188769.drho, fromBlocks_multiply] at hb
    have h11 := (fromBlocks_inj.mp hb).1
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at h11
    have hd := congrArg Matrix.det h11
    rw [det_mul, det_mul, Matrix.SpecialLinearGroup.det_coe, Matrix.SpecialLinearGroup.det_coe] at hd
    simp [OMA.S_mo_188769.D1, OMA.S_mo_188769.D2, Matrix.det_diagonal, Fin.prod_univ_three] at hd
    norm_num at hd
