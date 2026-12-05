import OMAStatements.S_mo_138022

open MeasureTheory Topology
open scoped ENNReal

namespace OMA.MO138022

abbrev E : Type := lp (fun _ : ℕ => ℂ) 2

noncomputable def w (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (n + 1)

noncomputable def pt (n : ℕ) : E := ((4 : ℝ)⁻¹ ^ (n + 1) : ℂ) • lp.single 2 n (1 : ℂ)

lemma w_ne_top (n : ℕ) : w n ≠ ∞ := by
  unfold w
  exact ENNReal.pow_ne_top (by norm_num)

lemma w_toReal (n : ℕ) : (w n).toReal = (2 : ℝ)⁻¹ ^ (n + 1) := by
  simp [w]

lemma norm_pt (n : ℕ) : ‖pt n‖ = (4 : ℝ)⁻¹ ^ (n + 1) := by
  rw [pt, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma summable_w_toReal : Summable (fun n : ℕ => (w n).toReal) := by
  simpa [w_toReal, pow_succ'] using
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹

noncomputable def x0 : E :=
  ⟨fun n : ℕ => ((2 : ℝ)⁻¹ ^ n : ℂ), by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    convert summable_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1) using 1
    ext n
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
    norm_num⟩

end OMA.MO138022

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138022.main) := by
  intro h
  let : MeasurableSpace OMA.MO138022.E := borel OMA.MO138022.E
  have : BorelSpace OMA.MO138022.E := ⟨rfl⟩
  have : MeasurableSingletonClass OMA.MO138022.E := ⟨fun _ => isClosed_singleton.measurableSet⟩
  let P : Measure OMA.MO138022.E :=
    Measure.sum (fun n => OMA.MO138022.w n • Measure.dirac (OMA.MO138022.pt n))
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one, OMA.MO138022.w]
    have hsum : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := by
      simp_rw [pow_succ']
      exact ENNReal.tsum_mul_left
    rw [hsum, ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hP_dirac_reg : ∀ x : OMA.MO138022.E, (Measure.dirac x).InnerRegular := by
    intro x
    refine ⟨fun s _ r hr => ?_⟩
    by_cases hx : x ∈ s
    · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
      simpa [hx] using hr
    · simp [hx] at hr
  have hP_reg : P.InnerRegular := by
    dsimp [P]
    infer_instance
  have h_sq_int : ∀ ψ : OMA.MO138022.E →ᴬ[ℂ] ℂ, Integrable (fun x => ‖ψ x‖ ^ 2) P := by
    intro ψ
    refine MeasureTheory.integrable_sum_dirac OMA.MO138022.w_ne_top ?_
    let C : ℝ := (‖ψ.contLinear‖ + ‖ψ 0‖) ^ 2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (OMA.MO138022.summable_w_toReal.mul_right C)
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (by positivity)]
    have hval : ψ (OMA.MO138022.pt n) = ψ.contLinear (OMA.MO138022.pt n) + ψ 0 := by
      simpa using ψ.map_vadd (0 : OMA.MO138022.E) (OMA.MO138022.pt n)
    have hle1 : ‖ψ (OMA.MO138022.pt n)‖ ≤ ‖ψ.contLinear‖ + ‖ψ 0‖ := by
      rw [hval]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (ψ.contLinear.le_opNorm _).trans ?_
      rw [OMA.MO138022.norm_pt]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) (by norm_num))
    exact pow_le_pow_left₀ (norm_nonneg _) hle1 2
  let U : Set (OMA.MO138022.E →ᴬ[ℂ] ℂ) := {φ | ‖φ OMA.MO138022.x0‖ < 1}
  have hU_open : OMA.S_mo_138022.IsWeakStarOpen U := by
    unfold OMA.S_mo_138022.IsWeakStarOpen
    rw [isOpen_induced_iff]
    refine ⟨(fun g : OMA.MO138022.E → ℂ => g OMA.MO138022.x0) ⁻¹' Metric.ball (0 : ℂ) 1,
      Metric.isOpen_ball.preimage
        (continuous_apply (A := fun _ : OMA.MO138022.E => ℂ) OMA.MO138022.x0),
      ?_⟩
    ext φ
    simp [U, Metric.mem_ball, dist_zero_right]
  let z0 : OMA.MO138022.E →ᴬ[ℂ] ℂ := ContinuousAffineMap.const ℂ OMA.MO138022.E 0
  have hz0 : z0 ∈ U := by simp [U, z0]
  obtain ⟨ε, hε_pos, hε⟩ := h OMA.MO138022.E OMA.MO138022.E P h_sq_int U hU_open z0 hz0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
  let φ : OMA.MO138022.E →ᴬ[ℂ] ℂ :=
    ((2 : ℂ) ^ k • lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).toContinuousAffineMap
  have hφ_apply : ∀ x : OMA.MO138022.E, φ x = (2 : ℂ) ^ k * x k := fun _ => rfl
  have hφ_not : φ ∉ U := by
    simp only [U, Set.mem_ofPred_eq, not_lt, hφ_apply]
    have hx : OMA.MO138022.x0 k = ((2 : ℝ)⁻¹ ^ k : ℂ) := rfl
    rw [hx]
    have hmul : (2 : ℂ) ^ k * ((2 : ℝ)⁻¹ ^ k : ℂ) = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [hmul, norm_one]
  have hφ_dist : OMA.S_mo_138022.dP P z0 φ < ε := by
    have hvar_le : OMA.S_mo_138022.var P (fun x => z0 x - φ x) ≤ ∫ x, ‖φ x‖ ^ 2 ∂P := by
      unfold OMA.S_mo_138022.var
      have hnorm : (fun x => ‖z0 x - φ x‖ ^ 2) = fun x => ‖φ x‖ ^ 2 := by
        ext x
        simp [z0]
      rw [hnorm]
      exact sub_le_self _ (sq_nonneg _)
    have hint_val : ∫ x, ‖φ x‖ ^ 2 ∂P = (2 : ℝ)⁻¹ ^ (3 * k + 5) := by
      rw [MeasureTheory.integral_sum_dirac OMA.MO138022.w_ne_top]
      have hterm : ∀ n : ℕ,
          (OMA.MO138022.w n).toReal • ‖φ (OMA.MO138022.pt n)‖ ^ 2 =
            if n = k then (2 : ℝ)⁻¹ ^ (3 * k + 5) else 0 := by
        intro n
        have hpt_val : OMA.MO138022.pt n k =
            ((4 : ℝ)⁻¹ ^ (n + 1) : ℂ) * Pi.single (M := fun _ : ℕ => ℂ) n (1 : ℂ) k := by
          simp [OMA.MO138022.pt]
        rw [smul_eq_mul, OMA.MO138022.w_toReal, hφ_apply, hpt_val]
        by_cases hnk : n = k
        · subst hnk
          simp only [↓reduceIte, Pi.single_eq_same, mul_one]
          have hnorm_val : ‖(2 : ℂ) ^ n * ((4 : ℝ)⁻¹ ^ (n + 1) : ℂ)‖ =
              (2 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ (n + 1) := by
            rw [norm_mul, norm_pow, Complex.norm_ofNat, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
          rw [hnorm_val, mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num]
          simp_rw [inv_pow, ← pow_mul]
          field_simp
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        · simp [hnk]
      simp_rw [hterm]
      rw [tsum_ite_eq]
    have hbound : (2 : ℝ)⁻¹ ^ (3 * k + 5) ≤ ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    unfold OMA.S_mo_138022.dP
    calc
      Real.sqrt (OMA.S_mo_138022.var P (fun x => z0 x - φ x))
          ≤ Real.sqrt (((2 : ℝ)⁻¹ ^ k) ^ 2) :=
        Real.sqrt_le_sqrt (hvar_le.trans (hint_val ▸ hbound))
      _ = (2 : ℝ)⁻¹ ^ k := Real.sqrt_sq (by positivity)
      _ < ε := hk
  exact hφ_not (hε φ hφ_dist)
