import OMAStatements.S_mo_124422

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma covering_circle {m : ℕ} (hm : 2 ≤ m) (z : ℂ) :
    ∃ j : Fin (2 * m),
      ‖z‖ * Real.cos (Real.pi / (2 * (m : ℝ))) ≤
        (Complex.exp (-Complex.I * ((Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) * z).re := by
  by_cases hz : z = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [hz]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set α : ℝ := Complex.arg z * (m : ℝ) / Real.pi
  set k : ℤ := round α
  have hα : |α - (k : ℝ)| ≤ 1 / 2 := abs_sub_round α
  set jNat : ℕ := (k % (2 * (m : ℤ))).toNat
  have hj_lt : jNat < 2 * m := by
    have h2m : (0 : ℤ) < 2 * (m : ℤ) := by omega
    have hnn : 0 ≤ k % (2 * (m : ℤ)) := Int.emod_nonneg k h2m.ne'
    have hlt : k % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos k h2m
    omega
  refine ⟨⟨jNat, hj_lt⟩, ?_⟩
  set θ : ℝ := Real.pi * (jNat : ℝ) / (m : ℝ)
  have hj_int : (jNat : ℤ) = k % (2 * (m : ℤ)) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  set q : ℤ := k / (2 * (m : ℤ))
  have hkq : (k : ℝ) - (jNat : ℝ) = (2 * (m : ℝ)) * (q : ℝ) := by
    have hdiv : (k : ℤ) = (2 * (m : ℤ)) * q + k % (2 * (m : ℤ)) := by
      simpa [q] using (Int.mul_ediv_add_emod k (2 * (m : ℤ))).symm
    have h1 : (k : ℤ) - (jNat : ℤ) = (2 * (m : ℤ)) * q := by
      rw [hj_int]
      omega
    exact_mod_cast h1
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdiff : Complex.arg z - θ = (Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ)) + 2 * Real.pi * (q : ℝ) := by
    calc Complex.arg z - θ
        = Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ) + ((k : ℝ) - (jNat : ℝ)) * Real.pi / (m : ℝ) := by
            dsimp [θ]
            ring
      _ = (Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ)) + 2 * Real.pi * (q : ℝ) := by
            rw [hkq]
            field_simp [hm_ne]
  have hcos_eq : Real.cos (Complex.arg z - θ) = Real.cos (Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ)) := by
    rw [hdiff]
    simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi (Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ)) q
  have h_abs_le : |Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ)| ≤ Real.pi / (2 * (m : ℝ)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ) = (α - (k : ℝ)) * (Real.pi / (m : ℝ)) := by
      dsimp [α]
      field_simp [hm_ne, hpi.ne']
    rw [h1, abs_mul, abs_of_pos (div_pos hpi hm_pos)]
    calc |α - (k : ℝ)| * (Real.pi / (m : ℝ))
        ≤ (1 / 2) * (Real.pi / (m : ℝ)) := by gcongr
      _ = Real.pi / (2 * (m : ℝ)) := by ring
  have hcos_ge : Real.cos (Real.pi / (2 * (m : ℝ))) ≤ Real.cos (Complex.arg z - θ) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hcos_eq, ← Real.cos_abs (Complex.arg z - (k : ℝ) * Real.pi / (m : ℝ))]
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ h_abs_le
    · exact ⟨abs_nonneg _, h_abs_le.trans (div_le_self Real.pi_pos.le (by linarith [hm2]))⟩
    · exact ⟨by positivity, div_le_self Real.pi_pos.le (by linarith [hm2])⟩
  have hz_polar : Complex.exp (-Complex.I * (θ : ℂ)) * z =
      (‖z‖ : ℂ) * Complex.exp ((Complex.arg z - θ : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [← mul_assoc, mul_comm (Complex.exp (-Complex.I * (θ : ℂ))) (‖z‖ : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : (Complex.exp (-Complex.I * (θ : ℂ)) * z).re = ‖z‖ * Real.cos (Complex.arg z - θ) := by
    rw [hz_polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  exact mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg z)

private lemma proj_hasSubgaussianMGF {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℂ} (hm : AEMeasurable X P) {b : ℝ} (hb : 0 < b)
    (hbound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ b) (θ : ℝ) :
    HasSubgaussianMGF
      (fun ω => (Complex.exp (-Complex.I * (θ : ℂ)) * X ω).re -
        ∫ ω', (Complex.exp (-Complex.I * (θ : ℂ)) * X ω').re ∂P)
      (‖b‖₊ ^ 2) P := by
  let f : ℂ → ℝ := fun z => (Complex.exp (-Complex.I * (θ : ℂ)) * z).re
  have hf_meas : Measurable f := (Complex.continuous_re.comp (continuous_const.mul continuous_id)).measurable
  have hYm : AEMeasurable (fun ω => f (X ω)) P := hf_meas.comp_aemeasurable hm
  have hYb : ∀ᵐ ω ∂P, f (X ω) ∈ Set.Icc (-b) b := by
    filter_upwards [hbound] with ω hω
    have hnorm : |f (X ω)| ≤ b := by
      calc |f (X ω)|
          ≤ ‖Complex.exp (-Complex.I * (θ : ℂ)) * X ω‖ := Complex.abs_re_le_norm _
        _ = ‖Complex.exp (-Complex.I * (θ : ℂ))‖ * ‖X ω‖ := norm_mul _ _
        _ = 1 * ‖X ω‖ := by
            have he : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [he, Complex.norm_exp_ofReal_mul_I]
        _ = ‖X ω‖ := one_mul _
        _ ≤ b := hω
    exact abs_le.mp hnorm
  have hsub := hasSubgaussianMGF_of_mem_Icc hYm hYb
  have hc : ((‖b - -b‖₊ / 2) ^ 2 : ℝ≥0) = ‖b‖₊ ^ 2 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm]
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hb.le]
    ring
  rw [hc] at hsub
  exact hsub

theorem OMA.solution : type_of% @OMA.S_mo_124422.main := by
  intro Ω _ P _ K hK X h_meas h_indep b ε hb hε h_bound m hm
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h_angle_pos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
      linarith [Real.pi_pos]
    · have : (2 : ℝ) * (m : ℝ) ≥ 4 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      calc Real.pi / (2 * (m : ℝ))
          ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) this
        _ < Real.pi / 2 := by linarith [Real.pi_pos]
  let c_cos : ℝ := Real.cos (Real.pi / (2 * (m : ℝ)))
  let θ : Fin (2 * m) → ℝ := fun j => Real.pi * (j : ℝ) / (m : ℝ)
  let proj : Fin (2 * m) → ℂ → ℝ := fun j z => (Complex.exp (-Complex.I * (θ j : ℂ)) * z).re
  let Y : Fin (2 * m) → Fin K → Ω → ℝ := fun j i ω => proj j (X i ω)
  let Z : Fin (2 * m) → Fin K → Ω → ℝ := fun j i ω => Y j i ω - ∫ ω', Y j i ω' ∂P
  have h_int_X : ∀ i, Integrable (X i) P := by
    intro i
    exact Integrable.of_bound (h_meas i).aestronglyMeasurable b (by filter_upwards [h_bound i] with ω hω; exact hω)
  have h_proj_int : ∀ j i, ∫ ω', Y j i ω' ∂P = proj j (∫ ω', X i ω' ∂P) := by
    intro j i
    dsimp [Y, proj]
    have hmul : Integrable (fun ω' => Complex.exp (-Complex.I * (θ j : ℂ)) * X i ω') P :=
      (h_int_X i).const_mul _
    calc ∫ ω', (Complex.exp (-Complex.I * (θ j : ℂ)) * X i ω').re ∂P
        = ∫ ω', Complex.reCLM (Complex.exp (-Complex.I * (θ j : ℂ)) * X i ω') ∂P := by
            simp_rw [Complex.reCLM_apply]
      _ = Complex.reCLM (∫ ω', Complex.exp (-Complex.I * (θ j : ℂ)) * X i ω' ∂P) :=
            Complex.reCLM.integral_comp_comm hmul
      _ = (Complex.exp (-Complex.I * (θ j : ℂ)) * ∫ ω', X i ω' ∂P).re := by
            rw [integral_const_mul, Complex.reCLM_apply]
  have h_sub : {ω | ε < ‖(∑ i : Fin K, X i ω) / (K : ℂ) -
      (∑ i : Fin K, ∫ ω', X i ω' ∂P) / (K : ℂ)‖} ⊆
      ⋃ j : Fin (2 * m), {ω | (K : ℝ) * (ε * c_cos) ≤ ∑ i : Fin K, Z j i ω} := by
    intro ω hω
    change ε < ‖(∑ i : Fin K, X i ω) / (K : ℂ) - (∑ i : Fin K, ∫ ω', X i ω' ∂P) / (K : ℂ)‖ at hω
    let z : ℂ := (∑ i : Fin K, X i ω) / (K : ℂ) - (∑ i : Fin K, ∫ ω', X i ω' ∂P) / (K : ℂ)
    obtain ⟨j, hj⟩ := covering_circle hm z
    simp only [Set.mem_iUnion]
    refine ⟨j, ?_⟩
    change (K : ℝ) * (ε * c_cos) ≤ ∑ i : Fin K, Z j i ω
    have h1 : ε * c_cos ≤ (Complex.exp (-Complex.I * ((Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) * z).re := by
      have : ε * c_cos ≤ ‖z‖ * c_cos := mul_le_mul_of_nonneg_right hω.le h_angle_pos.le
      exact this.trans hj
    have h2 : (Complex.exp (-Complex.I * ((Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ)) * z).re =
        (K : ℝ)⁻¹ * ∑ i : Fin K, Z j i ω := by
      have hz_eq : z = ((K : ℂ)⁻¹) * ∑ i : Fin K, (X i ω - ∫ ω', X i ω' ∂P) := by
        dsimp [z]
        rw [Finset.sum_sub_distrib, ← sub_div]
        ring
      rw [hz_eq, ← mul_assoc, mul_comm (Complex.exp (-Complex.I * ((Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ))) ((K : ℂ)⁻¹),
        mul_assoc, Finset.mul_sum]
      have h_ofReal : ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h_ofReal, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, Complex.sub_re]
      dsimp [Z, Y, proj, θ]
      rw [h_proj_int j i]
    rw [h2] at h1
    calc (K : ℝ) * (ε * c_cos)
        ≤ (K : ℝ) * ((K : ℝ)⁻¹ * ∑ i : Fin K, Z j i ω) := mul_le_mul_of_nonneg_left h1 hK_pos.le
      _ = ∑ i : Fin K, Z j i ω := by field_simp [hK_pos.ne']
  have h_union : P.real {ω | ε < ‖(∑ i : Fin K, X i ω) / (K : ℂ) -
      (∑ i : Fin K, ∫ ω', X i ω' ∂P) / (K : ℂ)‖} ≤
      ∑ j : Fin (2 * m), P.real {ω | (K : ℝ) * (ε * c_cos) ≤ ∑ i : Fin K, Z j i ω} := by
    calc P.real {ω | ε < ‖(∑ i : Fin K, X i ω) / (K : ℂ) -
          (∑ i : Fin K, ∫ ω', X i ω' ∂P) / (K : ℂ)‖}
        ≤ P.real (⋃ j : Fin (2 * m), {ω | (K : ℝ) * (ε * c_cos) ≤ ∑ i : Fin K, Z j i ω}) :=
          measureReal_mono h_sub
      _ ≤ ∑ j : Fin (2 * m), P.real {ω | (K : ℝ) * (ε * c_cos) ≤ ∑ i : Fin K, Z j i ω} :=
          measureReal_iUnion_fintype_le _
  have h_each : ∀ j : Fin (2 * m),
      P.real {ω | (K : ℝ) * (ε * c_cos) ≤ ∑ i : Fin K, Z j i ω} ≤
        Real.exp (-(K : ℝ) * ε ^ 2 * c_cos ^ 2 / (2 * b ^ 2)) := by
    intro j
    let g : Fin K → ℂ → ℝ := fun i z => proj j z - ∫ ω', Y j i ω' ∂P
    have hg_meas : ∀ i, Measurable (g i) := by
      intro i
      exact ((Complex.continuous_re.comp (continuous_const.mul continuous_id)).measurable).sub_const _
    have hZ_indep : iIndepFun (Z j) P := h_indep.comp g hg_meas
    let c₀ : ℝ≥0 := ‖b‖₊ ^ 2
    have hZ_subG : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        HasSubgaussianMGF (Z j i) c₀ P := by
      intro i _
      exact proj_hasSubgaussianMGF P (h_meas i) hb (h_bound i) (θ j)
    have h_hoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
      (by positivity : 0 ≤ (K : ℝ) * (ε * c_cos))
    refine h_hoeff.trans_eq ?_
    congr 1
    have hsum : (↑(∑ _i : Fin K, c₀) : ℝ) = (K : ℝ) * b ^ 2 := by
      simp [c₀, Real.norm_of_nonneg hb.le]
    rw [hsum]
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    field_simp [hK_ne, hb_ne]
  calc P.real {ω | ε < ‖(∑ i : Fin K, X i ω) / (K : ℂ) -
        (∑ i : Fin K, ∫ ω', X i ω' ∂P) / (K : ℂ)‖}
      ≤ ∑ j : Fin (2 * m), P.real {ω | (K : ℝ) * (ε * c_cos) ≤ ∑ i : Fin K, Z j i ω} := h_union
    _ ≤ ∑ _j : Fin (2 * m), Real.exp (-(K : ℝ) * ε ^ 2 * c_cos ^ 2 / (2 * b ^ 2)) :=
        Finset.sum_le_sum fun j _ => h_each j
    _ = (2 * (m : ℝ)) * Real.exp (-(K : ℝ) * ε ^ 2 * (Real.cos (Real.pi / (2 * (m : ℝ)))) ^ 2 / (2 * b ^ 2)) := by
        simp [c_cos, mul_comm]
