import OMAStatements.S_mo_358038

open OMA.S_mo_358038

private lemma permanent_symmetric (d b : ℝ) :
    (symmetricMatrix d b).permanent = d ^ 2 + b ^ 2 := by
  classical
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, h, Finset.sum_insert (by decide)]
  simp [Fin.prod_univ_two, symmetricMatrix, pow_two]

private lemma positive_symmetric (d b : ℝ) (h₁ : -d ≤ b) (h₂ : b ≤ d) :
    (symmetricMatrix d b).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, symmetricMatrix]
    nlinarith [mul_nonneg (show 0 ≤ d + b by linarith) (sq_nonneg (x 0 + x 1)),
      mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg (x 0 - x 1))]

private lemma log_derivative (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (2 * t / (1 + t ^ 2)) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)
  have hne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  convert h.log hne using 1 <;> simp

private lemma log_second_derivative (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x ^ 2))
      (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
  have hne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).div
    ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)) hne
  convert h using 1 <;> first | rfl | (simp; congr 1 <;> ring)

theorem OMA.solution : type_of% @OMA.S_mo_358038.main := by
  simp only [permanent_symmetric, one_pow]
  refine ⟨fun t ht ↦ positive_symmetric 1 t ht.1 ht.2, ?_,
    fun t ht ↦ positive_symmetric t 1 (by linarith [Set.mem_Ici.mp ht]) ht, ?_⟩
  · refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun t _ ↦ (log_derivative t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (log_derivative t).hasDerivWithinAt)
      (fun t _ ↦ (log_second_derivative t).hasDerivWithinAt) ?_
    intro t ht
    have hb := interior_subset ht
    have hsq : t ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith [hb.2])
        (show 0 ≤ 1 + t by linarith [hb.1])]
    exact div_nonneg (by linarith) (sq_nonneg _)
  · simp only [add_comm (_ ^ 2 : ℝ) 1]
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
      (fun t _ ↦ (log_derivative t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (log_derivative t).hasDerivWithinAt)
      (fun t _ ↦ (log_second_derivative t).hasDerivWithinAt) ?_
    intro t ht
    have hb : 1 ≤ t := interior_subset ht
    have hsq : 1 ≤ t ^ 2 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
