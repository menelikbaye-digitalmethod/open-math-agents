import OMAStatements.S_mo_186815
import Mathlib
open OMA.S_mo_186815
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_186815.main := by
  intro A _ _ _ _ _ F
  constructor
  · rintro ⟨f,hf,rfl⟩
    have h (r : ℝ≥0) := (Complex.hasSum_taylorSeries_of_entire hf 0 (r : ℂ)).summable.norm
    have hr (r : ℝ≥0) : Summable (fun n => ‖coeff f n‖ * (r : ℝ)^n) := by
      simpa [coeff, norm_mul, norm_smul, norm_pow, mul_assoc, mul_comm, mul_left_comm] using h r
    refine ⟨_,hr, fun x => Summable.hasSum ?_⟩
    apply Summable.of_norm_bounded (hr ‖x‖₊)
    intro n
    simpa [norm_smul] using mul_le_mul_of_nonneg_left (norm_pow_le x n) (norm_nonneg (coeff f n))
  · rintro ⟨c,hc,hF⟩
    let p := FormalMultilinearSeries.ofScalars ℂ c
    have hr : p.radius = ⊤ := p.radius_eq_top_of_summable_norm (by simpa [p] using hc)
    have hp := p.hasFPowerSeriesOnBall (hr ▸ ENNReal.zero_lt_top)
    refine ⟨p.sum, ?_, ?_⟩
    · simpa [hr, differentiableOn_univ] using hp.differentiableOn
    · funext x
      rw [← (hF x).tsum_eq]
      unfold entireCalc
      congr 1
      funext n
      congr 1
      have hfac := hp.factorial_smul (1 : ℂ) n
      change n.factorial • ((FormalMultilinearSeries.ofScalars ℂ c n) fun _ => (1:ℂ)) = _ at hfac
      rw [FormalMultilinearSeries.ofScalars_apply_eq] at hfac
      simp only [one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
      rw [coeff, iteratedDeriv_eq_iteratedFDeriv, ← hfac]
      have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hn]
