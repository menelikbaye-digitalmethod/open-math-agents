import OMAStatements.S_mo_107121

open Matrix OMA.S_mo_107121
open scoped ENNReal NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107121.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
  have hz : zeros A = zeros B := by
    classical
    have eqA : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p => A p.1 p.2 = 0) =
        {(0,1),(1,0),(1,1)} := by
      ext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [A]
    have eqB : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p => B p.1 p.2 = 0) =
        {(0,0),(1,0),(1,1)} := by
      ext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [B]
    rw [zeros, zeros, eqA, eqB]
    decide
  have hr := h 2 (by decide) 0 1 (by norm_num) A B
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A, Set.mem_Icc])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [B, Set.mem_Icc]) hz
  have hb : (B.map Complex.ofReal)^2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, B]
  have hle := spectrum.spectralRadius_pow_le (𝕜 := ℂ) (B.map Complex.ofReal) 2 (by decide)
  rw [hb, spectrum.spectralRadius_zero] at hle
  have hzero : spectralRadius ℂ (B.map Complex.ofReal) = 0 := by simpa using hle
  have hmem : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [Matrix.det_fin_two, A, Matrix.sub_apply, Matrix.map_apply]
  have hpos := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ (A.map Complex.ofReal)) =>
      (‖z‖₊ : ℝ≥0∞)) 1 hmem
  change (‖(1:ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) at hpos
  simp [hr, hzero] at hpos
