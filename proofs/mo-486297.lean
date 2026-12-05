import OMAStatements.S_mo_486297

open OMA.S_mo_486297
open MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators ENNReal Topology

private theorem fourier_norm_sq (n : ℕ) (i j : Fin n) :
    ‖fourierMatrix n i j‖ ^ 2 = (n : ℝ)⁻¹ := by
  rw [fourierMatrix, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem sum_basis (n : ℕ) (j : Fin n) (a : Fin n → ℝ) :
    (∑ i : Fin n, a i * ‖(Pi.single j (1 : ℂ) : Fin n → ℂ) i‖ ^ 2) = a j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem coordinate_bound {Ω : Type*} {n : ℕ} (μ S : ℝ)
    (σ : ℕ → ℝ) (w : ℕ → Ω → ℝ) (hμ : 0 < μ)
    (hσ : ∀ i, |σ i| ≤ S) {ω : Ω} (hω : ω ∈ dominates n μ σ w) (j : Fin n) :
    w j.val ω ≤ 2 + μ * S ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have hx : (Pi.single j (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
    intro h
    have := congrFun h j
    simp at this
  have horig := hω (Pi.single j 1) hx
  have hnorm : (∑ i : Fin n, ‖(Pi.single j (1 : ℂ) : Fin n → ℂ) i‖ ^ 2) = 1 := by
    simpa using sum_basis n j (fun _ => 1)
  rw [sum_basis, hnorm, mul_one, Matrix.mulVec_single_one] at horig
  simp only [Matrix.col, Matrix.transpose_apply, fourier_norm_sq] at horig
  have hsum : (∑ i : Fin n, σ i.val ^ 2 * (n : ℝ)⁻¹) ≤ S ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, S ^ 2 * (n : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hσ i.val) 2
      _ = S ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  exact horig.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hμ.le))

private theorem gamma_cdf_lt_one (α K : ℝ) (ha : 0 < α) (hK : 0 ≤ K) :
    gammaMeasure α α (Set.Iic K) < 1 := by
  let _ : IsProbabilityMeasure (gammaMeasure α α) := isProbabilityMeasure_gammaMeasure ha ha
  have hp : 0 < gammaMeasure α α (Set.Ioi K) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ioi]
    change 0 < ∫⁻ x in Set.Ioi K, ENNReal.ofReal (gammaPDFReal α α x)
    rw [setLIntegral_pos_iff (measurable_gammaPDFReal α α).ennreal_ofReal]
    have hsub : Set.Ioi K ⊆ Function.support (gammaPDF α α) ∩ Set.Ioi K := by
      intro x hx
      exact ⟨ne_of_gt (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha ha (hK.trans_lt hx))), hx⟩
    exact (by simp : 0 < volume (Set.Ioi K)).trans_le (measure_mono hsub)
  refine lt_of_le_of_ne prob_le_one ?_
  intro h
  have hz := (prob_compl_eq_zero_iff (μ := gammaMeasure α α) measurableSet_Iic).mpr h
  exact hp.ne' (by simpa using hz)

theorem OMA.solution : type_of% @OMA.S_mo_486297.main := by
  intro Ω _ ν _ α μ S σ w ha hμ _hS hσ hw hind hlaw
  let K := 2 + μ * S ^ 2
  let q := gammaMeasure α α (Set.Iic K)
  have hq : q < 1 := gamma_cdf_lt_one α K ha (by dsimp [K]; positivity)
  have hdist (i : ℕ) : ν (w i ⁻¹' Set.Iic K) = q := by
    rw [← Measure.map_apply (hw i) measurableSet_Iic, hlaw i]
  have hbound (n : ℕ) : ν (dominates n μ σ w) ≤ q ^ n := by
    calc
      _ ≤ ν (⋂ i ∈ Finset.range n, w i ⁻¹' Set.Iic K) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
        intro i hi
        exact coordinate_bound μ S σ w hμ hσ hω ⟨i, Finset.mem_range.mp hi⟩
      _ = ∏ i ∈ Finset.range n, ν (w i ⁻¹' Set.Iic K) :=
        hind.measure_inter_preimage_eq_mul (Finset.range n) (fun _ _ => measurableSet_Iic)
      _ = q ^ n := by simp [hdist]
  refine ⟨q, hq, hbound, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (fun _ => bot_le) hbound
