import OMAStatements.S_mo_325679

open OMA.S_mo_325679 MeasureTheory ProbabilityTheory Filter Matrix

theorem OMA.solution : type_of% @OMA.S_mo_325679.main := by
  classical
  constructor
  · intro n Ω _ μ _ X S hS hm hb hz hc t ht
    let Q (w : Ω) := quad S (fun i => X i w)
    have hX (i) : MemLp (X i) 2 μ :=
      memLp_of_bounded (hb.mono fun w hw => abs_le.mp (hw i)) (hm i).aestronglyMeasurable 2
    have prodInt (i j) : Integrable (fun w => X i w * X j w) μ := (hX i).integrable_mul (hX j)
    have moment (i j) : ∫ w, X i w * X j w ∂μ = S j i := by
      have h := hc j i
      rw [covariance_eq_sub (hX j) (hX i), hz, zero_mul, sub_zero] at h
      simpa [Pi.mul_apply, mul_comm] using h
    have meanQ : ∫ w, Q w ∂μ = n := by
      change (∫ w, ∑ i, ∑ j, S⁻¹ i j * (X i w * X j w) ∂μ) = n
      have h (i j) := (prodInt i j).const_mul (S⁻¹ i j)
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
      simp_rw [integral_finsetSum _ (fun j _ => h _ j), integral_const_mul, moment]
      change (S⁻¹ * S).trace = _
      rw [Matrix.nonsing_inv_mul _ ((S.isUnit_iff_isUnit_det).mp hS.isUnit)]
      simp
    have rangeQ : ∀ᵐ w ∂μ, Q w ∈ Set.Icc 0 (bound S⁻¹) := by
      filter_upwards [hb] with w hw
      constructor
      · have h := hS.inv.posSemidef.dotProduct_mulVec_nonneg (fun i => X i w)
        simpa [Q, quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_assoc] using h
      · apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ |S⁻¹ i j * (X i w * X j w)| := le_abs_self _
          _ ≤ |S⁻¹ i j| := by
            rw [abs_mul, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (mul_le_one₀ (hw i) (abs_nonneg _) (hw j))
    have mQ : AEMeasurable Q μ := by
      dsimp [Q, quad]
      fun_prop
    have ch := meas_ge_le_variance_div_sq (memLp_of_bounded rangeQ mQ.aestronglyMeasurable 2) ht
    have bd := variance_le_sub_mul_sub rangeQ mQ
    rw [meanQ] at ch bd
    exact ch.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by simpa using bd) (sq_nonneg t)))
  · intro n
    dsimp only
    let sign (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then 1 else -1
    have signSq (s : Fin n → Bool) (i : Fin n) : sign s i * sign s i = 1 := by
      cases h : s i <;> norm_num [sign, h]
    let flip (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.piCongrRight fun k => if k = i then Equiv.boolNot else Equiv.refl Bool
    have changeSign (i) (s : Fin n → Bool) : sign (flip i s) i = -sign s i := by
      cases h : s i <;> norm_num [sign, flip, h, Equiv.piCongrRight]
    have unchanged {i j : Fin n} (h : i ≠ j) (s) : sign (flip i s) j = sign s j := by
      simp [sign, flip, h.symm, Equiv.piCongrRight]
    have cancel (i : Fin n) (f : (Fin n → Bool) → ℝ) (hf : ∀ s, f (flip i s) = -f s) :
        ∑ s, f s = 0 := by
      have h := (flip i).sum_comp f
      simp_rw [hf, Finset.sum_neg_distrib] at h
      linarith
    have invS : ((2 : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      apply Matrix.inv_eq_left_inv
      simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b s i
      cases b <;> cases h : s i <;> norm_num [sample, h]
    · intro i
      simpa [avg, Fintype.sum_bool, sample, sign] using
        congrArg (fun r : ℝ => r / (2 * 2 ^ n)) (cancel i (fun s => sign s i) (changeSign i))
    · intro i j
      by_cases h : i = j
      · subst j
        change avg (fun b s => sample b s i * sample b s i) = _
        unfold avg
        rw [Fintype.sum_bool]
        simp only [sample, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        change (∑ s, sign s i * sign s i) / _ = _
        simp [signSq, Fintype.card_pi, Matrix.smul_apply, smul_eq_mul] <;> field_simp <;> ring
      · have h0 := cancel i (fun s => sign s i * sign s j) (fun s => by
          try dsimp only
          rw [changeSign, unchanged h, neg_mul])
        simpa [avg, Fintype.sum_bool, sample, sign, Matrix.smul_apply, Matrix.one_apply_ne h, h] using
          congrArg (fun r : ℝ => r / (2 * 2 ^ n)) h0
    · intro b s
      cases b
      · simp [sample, quad]
      · simp only [quad, invS, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          sample, ↓reduceIte]
        change |(∑ i : Fin n, ∑ j : Fin n, ((2 : ℝ) * (if i = j then 1 else 0 : ℝ)) *
            (sign s i * sign s j)) - n| = n
        clear cancel unchanged changeSign flip invS
        have row (i : Fin n) : (∑ j : Fin n, (2 * (if i = j then 1 else 0 : ℝ)) *
            (sign s i * sign s j)) = 2 := by
          rw [Finset.sum_eq_single i]
          · simp [signSq]
          · intro j _ hji
            simp [Ne.symm hji]
          · simp
        simp_rw [row]
        simp [Finset.sum_const, nsmul_eq_mul]
        rw [show (n:ℝ) * 2 - n = n by ring, abs_of_nonneg (Nat.cast_nonneg n)]
