import OMAStatements.S_mo_314038
import Mathlib

namespace OMA.P244b

noncomputable def sec (p : ℝ × ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, p.1, 0; 0, 1, p.2; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

noncomputable def hm (c : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, c; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem sec_coe (p : ℝ × ℝ) :
    ((sec p : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, p.1, 0; 0, 1, p.2; 0, 0, 1] := rfl

theorem hm_coe (c : ℝ) :
    ((hm c : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, c; 0, 1, 0; 0, 0, 1] := rfl

end OMA.P244b

open OMA.S_mo_314038 OMA.P244b in
theorem OMA.solution : type_of% @OMA.S_mo_314038.main := by
  have sG : ∀ p, InG (sec p) := by
    intro p
    simp [InG, sec_coe]
  refine ⟨⟨sec, ?_, sG, ?_⟩, ?_⟩
  · rw [show (fun p => ((sec p : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)) = fun p => !![1, p.1, 0; 0, 1, p.2; 0, 0, 1] from rfl]
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · intro g hg
    obtain ⟨g00, g11, g22, g10, g20, g21⟩ := hg
    refine ⟨(g 0 1, g 1 2), ⟨hm (g 0 2), ?_, ?_⟩, ?_⟩
    · simp [InH, InG, hm_coe]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
          sec_coe, hm_coe, g00, g11, g22, g10, g20, g21]
    · rintro q ⟨h, ⟨⟨h00, h11, h22, h10, h20, h21⟩, h01, h12⟩, e⟩
      have e1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1) e
      have e2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) e
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
          sec_coe, h11, h22, h21, h01, h12] at e1 e2
      ext
      · simp [e1]
      · simp [e2]
  · rintro ⟨K, hKG, hKH, hsurj⟩
    obtain ⟨k1, hk1, h1, ⟨⟨a00, a11, a22, a10, a20, a21⟩, a01, a12⟩, e1⟩ := hsurj (sec (1, 0)) (sG _)
    obtain ⟨k2, hk2, h2, ⟨⟨b00, b11, b22, b10, b20, b21⟩, b01, b12⟩, e2⟩ := hsurj (sec (0, 1)) (sG _)
    obtain ⟨c00, c11, c22, c10, c20, c21⟩ := hKG k1 hk1
    obtain ⟨d00, d11, d22, d10, d20, d21⟩ := hKG k2 hk2
    have f1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1) e1
    have f2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) e1
    have f3 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1) e2
    have f4 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) e2
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
      sec_coe, a11, a22, a21, a01, a12, b11, b22, b21, b01, b12,
      c00, c11, c10, d00, d11, d10] at f1 f2 f3 f4
    set m := (k2 * k1)⁻¹ * (k1 * k2) with hmdef
    have hmK : m ∈ K := K.mul_mem (K.inv_mem (K.mul_mem hk2 hk1)) (K.mul_mem hk1 hk2)
    have hmeq : k2 * k1 * m = k1 * k2 := by rw [hmdef, mul_inv_cancel_left]
    obtain ⟨m00, m11, m22, m10, m20, m21⟩ := hKG m hmK
    have g1 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1) hmeq
    have g2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) hmeq
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
      c00, c11, c22, c10, c20, c21, d00, d11, d22, d10, d21, m11, m22, m21,
      ← f1, ← f2, ← f3, ← f4] at g1 g2
    have hm1 : m = 1 := hKH m hmK ⟨⟨m00, m11, m22, m10, m20, m21⟩, by linarith, by linarith⟩
    rw [hm1, mul_one] at hmeq
    have g3 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ =>
        (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2) hmeq
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
      c00, c22, d00, d22,
      ← f1, ← f2, ← f3, ← f4] at g3
    linarith

