import OMAStatements.S_mo_357436

open OMA.S_mo_357436 Matrix Set

private lemma ssmul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : sqDot (r • x) = r ^ 2 * sqDot x := by
  simp only [sqDot, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_357436.main := by
  intro n A
  have smv (x : Fin n → ℝ) : sqDot (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
    rw [sqDot, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_comm, mulVec_transpose]
  have snn (x : Fin n → ℝ) : 0 ≤ sqDot x := by
    unfold sqDot dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨fun ⟨f, _, _, hf⟩ => ?_, fun ⟨c, hc0, hA⟩ => ?_⟩
  · cases n with
    | zero => exact ⟨0, le_rfl, Matrix.ext fun i => i.elim0⟩
    | succ n =>
      let c := derivWithin f (Ici 0) 1
      have s1 (i : Fin (n + 1)) : sqDot (Pi.single i (1 : ℝ)) = 1 := by
        simp [sqDot, dotProduct, Pi.single_apply]
      have hc0 : 0 ≤ c := by
        have := hf (Pi.single 0 1); rw [s1] at this; dsimp [c]; rw [← this]; exact snn _
      have hq (x : Fin (n + 1) → ℝ) : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = c * sqDot x := by
        rw [← smv]
        by_cases hx : sqDot x = 0
        · unfold sqDot dotProduct at hx
          have hx0 : x = 0 := funext fun i => mul_self_eq_zero.mp <|
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp hx i (Finset.mem_univ _)
          simp [hx0, sqDot]
        · have hp : 0 < sqDot x := (snn x).lt_of_ne' hx
          let r := Real.sqrt (sqDot x)
          have hr2 : r ^ 2 = sqDot x := Real.sq_sqrt hp.le
          have hfy := hf (r⁻¹ • x)
          rw [ssmul, inv_pow, hr2, inv_mul_cancel₀ hp.ne', mulVec_smul, ssmul, inv_pow, hr2] at hfy
          exact (eq_inv_mul_iff_mul_eq₀ hp.ne').mp hfy.symm |>.symm.trans (mul_comm _ _)
      have hd (i : Fin (n + 1)) : (Aᵀ * A) i i = c := by
        simpa [dotProduct, mulVec, Pi.single_apply, s1] using hq (Pi.single i 1)
      refine ⟨c, hc0, Matrix.ext fun i j => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [hd]
      · have hij' := hq (Pi.single i 1 + Pi.single j 1)
        rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, sqDot, dotProduct_add,
          add_dotProduct, add_dotProduct] at hij'
        simp only [dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hij, Ne.symm hij] at hij'
        have hsym : (Aᵀ * A) j i = (Aᵀ * A) i j := by
          simpa [transpose_apply] using congrFun (congrFun (transpose_mul Aᵀ A) i) j
        simp only [Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_eq_mul, mul_zero]
        linarith [hd i, hd j]
  · refine ⟨fun t => c / 2 * t ^ 2, (convexOn_pow 2).smul (by positivity),
      ((differentiable_pow 2).const_mul _).differentiableOn, fun x => ?_⟩
    have hd : HasDerivAt (fun t : ℝ => c / 2 * t ^ 2) (c * sqDot x) (sqDot x) := by
      simpa using ((hasDerivAt_pow 2 (sqDot x)).const_mul (c / 2)).congr_deriv (by ring)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ (snn x)),
      smv, hA, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, sqDot]
