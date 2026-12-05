import OMAStatements.S_mo_57680

namespace ZetaAux

open Matrix OMA.S_mo_57680

/-- The all-ones `2 × 2` matrix. -/
def L2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

lemma L2_apply (i j : Fin 2) : L2 i j = 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The row vector `(1, 1)`. -/
def r2 : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

lemma L2_eq : L2 = r2ᴴ * r2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [L2, r2, Matrix.mul_apply]

lemma M_apply (s : ℂ) (i j : Fin 2) : M s L2 i j = if i = j then s - 1 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [M, L2]

end ZetaAux

open Matrix OMA.S_mo_57680 ZetaAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_57680.main) := by
  intro h
  have hsym : L2.IsSymm := by
    ext i j; simp [L2_apply]
  have hpsd : L2.PosSemidef := by
    rw [L2_eq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hnn : ∀ i j, 0 ≤ L2 i j := fun i j => by rw [L2_apply]; norm_num
  have hirr : Irred L2 := by
    rintro ⟨σ, m, hm0, hm2, hz⟩
    have := hz 1 0 (by simp; omega) (by simp; omega)
    rw [L2_apply] at this
    norm_num at this
  set s : ℂ := ⟨3, 3⟩ with hs
  have hspec : ∀ μ ∈ spectrum ℂ (M s L2), 0 < μ.re := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two] at hμ
    simp [M_apply, Matrix.algebraMap_matrix_apply] at hμ
    have hfac : (μ - s) * (μ - s + 2) = 0 := by linear_combination hμ
    rcases mul_eq_zero.mp hfac with h1 | h1
    · have : μ = s := by linear_combination h1
      rw [this, hs]; norm_num
    · have : μ = s - 2 := by linear_combination h1
      rw [this, hs]; simp; norm_num
  have key := h 2 L2 hsym hpsd hnn hirr s (by rw [hs]; norm_num) hspec 0 1
  have hd : (M s L2).det = ⟨-6, 12⟩ := by
    rw [Matrix.det_fin_two]
    simp only [M_apply]
    simp
    apply Complex.ext <;> simp [hs] <;> norm_num
  have hinv : (M s L2)⁻¹ 0 1 = ((M s L2).det)⁻¹ := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [M_apply, Ring.inverse_eq_inv']
  rw [hinv, hd, Complex.inv_re] at key
  simp [Complex.normSq_apply] at key
  norm_num at key
