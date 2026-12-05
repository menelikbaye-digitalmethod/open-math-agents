import OMAStatements.S_mo_296469

open Matrix

private lemma two_dvd_of_toZMod_eq_zero (z : ℤ_[2]) (h : PadicInt.toZMod z = 0) :
    ∃ y : ℤ_[2], z = 2 * y := by
  have hmem : z ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact h
  have hdvd : (2 : ℤ_[2]) ∣ z := by simpa using Ideal.mem_span_singleton.mp hmem
  exact hdvd

private lemma toZMod_two : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  exact (map_ofNat PadicInt.toZMod 2).trans (by decide : (2 : ZMod 2) = 0)

private lemma toZMod_four : PadicInt.toZMod (4 : ℤ_[2]) = 0 := by
  exact (map_ofNat PadicInt.toZMod 4).trans (by decide : (4 : ZMod 2) = 0)

theorem OMA.solution : type_of% @OMA.S_mo_296469.main := by
  refine ⟨!![(2 : ℤ_[2]), -1; 0, 4], diagonal ![(2 : ℤ_[2]), 4], !![(2 : ℤ_[2]), 1; 0, 1],
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, toZMod_two, toZMod_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro x y hxy
    have h0 := congr_fun hxy 0
    have h1 := congr_fun hxy 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, zero_add] at h0 h1
    ext i
    fin_cases i
    · have h2 : (2 : ℤ_[2]) * x 0 = (2 : ℤ_[2]) * y 0 := by
        rw [h1] at h0
        exact add_right_cancel h0
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ≠ 0) h2
    · exact h1
  · intro x
    set z : ℤ_[2] := x 0 - x 1
    have hcase : PadicInt.toZMod z = 0 ∨ PadicInt.toZMod z = 1 := by
      generalize PadicInt.toZMod z = w
      fin_cases w
      · left; rfl
      · right; rfl
    rcases hcase with hz0 | hz1
    · obtain ⟨y0, hy0⟩ := two_dvd_of_toZMod_eq_zero z hz0
      refine ⟨0, ![y0, x 1], ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination hy0
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hz1' : PadicInt.toZMod (z - 1) = 0 := by
        rw [map_sub, map_one, hz1, sub_self]
      obtain ⟨y0, hy0⟩ := two_dvd_of_toZMod_eq_zero (z - 1) hz1'
      refine ⟨1, ![y0, x 1], ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination hy0
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨e, he⟩
    have hD : (diagonal ![(2 : ℤ_[2]), 4]).map PadicInt.toZMod = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toZMod_two, toZMod_four]
    have hM : (!![(2 : ℤ_[2]), -1; 0, 4]).map PadicInt.toZMod *ᵥ ![0, 1] = ![1, 0] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, toZMod_two, toZMod_four]
    have h0 := he ![0, 1]
    rw [hM, hD, Matrix.zero_mulVec] at h0
    have hinj : (![(1 : ZMod 2), 0]) = 0 := e.injective (by rw [h0, map_zero])
    have := congr_fun hinj 0
    simp at this
