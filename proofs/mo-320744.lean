import OMAStatements.S_mo_320744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320744.main := by
  rintro ⟨g, hg⟩
  let M0 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨!![2, 0; 0, 1/2], by simp [Matrix.det_fin_two]⟩
  have hmem : g * M0 * g⁻¹ ∈ (fun M => g * M * g⁻¹) ''
      {M : Matrix.SpecialLinearGroup (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} :=
    ⟨M0, ⟨by simp [M0], by simp [M0]⟩, rfl⟩
  rw [hg] at hmem
  obtain ⟨h1, h2⟩ := hmem
  have hdet := (g * M0 * g⁻¹).2
  have hgd := g.2
  have hc : ((g * M0 * g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      = (g : Matrix (Fin 2) (Fin 2) ℝ) * !![2, 0; 0, 1/2] *
        Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]; rfl
  rw [hc] at h1 h2 hdet
  rw [Matrix.det_fin_two] at hdet hgd
  rw [Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℝ)] at h1 h2 hdet
  simp [Matrix.adjugate_fin_two_of] at h1 h2 hdet
  set a := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  nlinarith [sq_nonneg (a*d+b*c), sq_nonneg (a*c), sq_nonneg (b*d), sq_nonneg (a*b), sq_nonneg (c*d)]
