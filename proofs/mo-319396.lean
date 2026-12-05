import OMAStatements.S_mo_319396

open MeasureTheory Set OMA.S_mo_319396
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_319396.main := by
  let K (j : ℕ) (x : I) : ℝ := x.1 ^ 2 * (1 - x.1 ^ 2) ^ j
  have ke (j : ℕ) (x : I) : K j x = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * j.choose i * x.1 ^ (2 * i + 2) := by
    dsimp [K]; rw [sub_eq_add_neg, add_comm 1, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, neg_pow, ← pow_mul, pow_add]; ring
  have kn (j : ℕ) (x : I) : 0 ≤ K j x := mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 x.2))) _)
  refine ⟨fun μ hμ => ?_, ?_⟩
  · have hi (j i : ℕ) : Integrable (fun x : I => (-1 : ℝ) ^ i * j.choose i * x.1 ^ (2 * i + 2)) μ := (hμ (2 * i + 2) (by omega)).const_mul _
    have hk (j : ℕ) : Integrable (K j) μ := by rw [funext (ke j)]; exact integrable_finsetSum _ fun i _ => hi j i
    have hR (j : ℕ) : ENNReal.ofReal (term (moment μ) j) = ∫⁻ x, ENNReal.ofReal (K j x) ∂μ := by
      rw [show term (moment μ) j = ∫ x, K j x ∂μ by simp_rw [ke]; rw [integral_finsetSum _ fun i _ => hi j i]; simp only [term, moment, integral_const_mul],
        ofReal_integral_eq_lintegral_ofReal (hk j) (.of_forall (kn j))]
    have sk (x : I) : (∑' j, ENNReal.ofReal (K j x)) = ({origin} : Set I)ᶜ.indicator 1 x := by
      by_cases hz : x.1 = 0
      · have hx : x = origin := Subtype.ext hz; subst hx; simp [K, origin]
      · rw [indicator_of_mem (show x ∈ ({origin} : Set I)ᶜ from fun hm => hz (congrArg Subtype.val (mem_singleton_iff.1 hm))), Pi.one_apply]
        have hx2 : 0 < x.1 ^ 2 := sq_pos_of_ne_zero hz
        have hsum : HasSum (fun j => K j x) 1 := by
          have h := (hasSum_geometric_of_lt_one (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 x.2))) (sub_lt_self 1 hx2)).mul_left (x.1 ^ 2)
          rwa [sub_sub_cancel, mul_inv_cancel₀ hx2.ne'] at h
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => kn j x) hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
    rw [← measure_add_measure_compl (μ := μ) (measurableSet_singleton origin)]
    simp_rw [hR]; rw [← lintegral_tsum fun j => (hk j).aemeasurable.ennreal_ofReal]; simp_rw [sk]
    rw [lintegral_indicator_one (measurableSet_singleton _).compl]
  · let μ : Measure I := Measure.dirac origin; let ν : Measure I := (⊤ : ℝ≥0∞) • μ
    refine ⟨μ, ν, by simp [μ], by simp [ν, μ], fun n hn => ?_⟩
    have hv : (fun x : I => x.1 ^ n) =ᵐ[μ] fun _ => (0 : ℝ) := by
      rw [show ae μ = pure origin from ae_dirac_eq _]; simp [Filter.EventuallyEq, origin, hn.ne']
    have hw : (fun x : I => x.1 ^ n) =ᵐ[ν] fun _ => (0 : ℝ) := Measure.ae_smul_measure hv _
    exact ⟨(integrable_zero I ℝ μ).congr hv.symm, (integrable_zero I ℝ ν).congr hw.symm, by unfold moment; rw [integral_congr_ae hv, integral_congr_ae hw]; simp⟩
