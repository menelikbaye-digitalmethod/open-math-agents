import OMAStatements.S_mo_135769
import Mathlib

namespace W135769
open MeasureTheory
open scoped ENNReal

variable {X : Type*} {𝕜 : Type*} [RCLike 𝕜]

noncomputable def sg (h : X → 𝕜) (y : X) : 𝕜 := (‖h y‖⁻¹ : ℝ) • (starRingEnd 𝕜) (h y)

lemma sg_norm (h : X → 𝕜) (y : X) : ‖sg h y‖ ≤ 1 := by
  unfold sg
  rw [norm_smul, RCLike.norm_conj, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  by_cases h0 : ‖h y‖ = 0
  · rw [h0]; simp
  · rw [inv_mul_cancel₀ h0]

lemma sg_mul (h : X → 𝕜) (y : X) : h y * sg h y = ((‖h y‖ : ℝ) : 𝕜) := by
  unfold sg
  rw [mul_smul_comm, RCLike.mul_conj, RCLike.real_smul_eq_coe_mul]
  by_cases h0 : ‖h y‖ = 0
  · rw [h0]; simp
  · have e : (‖h y‖⁻¹ * ‖h y‖^2 : ℝ) = ‖h y‖ := by field_simp
    exact_mod_cast congrArg (fun r : ℝ => (r : 𝕜)) e

lemma ae_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} (g : Lp 𝕜 ∞ μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑g) (μ := μ)] with y hy
  rw [Lp.norm_def, eLpNorm_exponent_top]
  have hne : eLpNormEssSup g μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]; exact Lp.eLpNorm_ne_top g
  have := ENNReal.toReal_mono hne hy
  rwa [toReal_enorm] at this

end W135769

open W135769 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_135769.main := by
  intro d 𝕜 _ K T hK hT
  haveI : Fact ((1:ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense
    (Lp 𝕜 1 (volume : Measure (Fin d → ℝ)))
  have hmem : ∀ h : Lp 𝕜 1 (volume : Measure (Fin d → ℝ)),
      MemLp (sg (h : (Fin d → ℝ) → 𝕜)) ∞ volume := by
    intro h
    refine memLp_top_of_bound ?_ 1 (Filter.Eventually.of_forall (sg_norm _))
    have hh : Measurable (h : (Fin d → ℝ) → 𝕜) := (Lp.stronglyMeasurable h).measurable
    exact ((hh.norm.inv).smul (RCLike.continuous_conj.measurable.comp hh)).aestronglyMeasurable
  have hFn : ∀ h, ‖(hmem h).toLp _‖ ≤ 1 := by
    intro h
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    have := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure (Fin d → ℝ)))
      (Filter.Eventually.of_forall (sg_norm (h : (Fin d → ℝ) → 𝕜)))
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one this
  have h1mem : MemLp (fun _ : Fin d → ℝ => (1:𝕜)) ∞ volume := memLp_top_const 1
  have hKint : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), Integrable (fun y => K (x, y)) volume := by
    filter_upwards [hT (h1mem.toLp _)] with x hx
    refine hx.1.congr ?_
    filter_upwards [h1mem.coeFn_toLp] with y hy
    rw [hy, mul_one]
  have hS : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ h ∈ S,
      (Integrable (fun y => K (x, y) * (hmem h).toLp _ y) volume ∧
        (T ((hmem h).toLp _)) x = ∫ y, K (x, y) * (hmem h).toLp _ y) ∧
      ‖(T ((hmem h).toLp _)) x‖ ≤ ‖T‖ := by
    rw [ae_ball_iff hSc]
    intro h _
    filter_upwards [hT ((hmem h).toLp _), ae_norm_le (T ((hmem h).toLp _))] with x hx hbx
    refine ⟨hx, hbx.trans ?_⟩
    calc ‖T ((hmem h).toLp _)‖ ≤ ‖T‖ * ‖(hmem h).toLp _‖ := T.le_opNorm _
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (hFn h) (norm_nonneg _)
      _ = ‖T‖ := mul_one _
  filter_upwards [hKint, hS] with x hkx hSx
  rw [← ofReal_integral_norm_eq_lintegral_enorm hkx]
  apply ENNReal.ofReal_le_ofReal
  rw [← L1.norm_of_fun_eq_integral_norm hkx]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨h, hhS, hdist⟩ := hSd.exists_dist_lt (hkx.toL1 _) (half_pos hε)
  obtain ⟨⟨hint, hTx⟩, hbd⟩ := hSx h hhS
  have hco := (hmem h).coeFn_toLp
  have hKs : Integrable (fun y => K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y) volume := by
    refine hint.congr ?_
    filter_upwards [hco] with y hy
    rw [hy]
  have hh : Integrable (h : (Fin d → ℝ) → 𝕜) volume := L1.integrable_coeFn h
  have hdiff : Integrable (fun y => ‖h y - K (x, y)‖) volume := (hh.sub hkx).norm
  have hA : ‖h‖ = ∫ y, ‖h y‖ := L1.norm_eq_integral_norm h
  have hB : ∫ y, ‖h y‖ ≤ ∫ y, (RCLike.re (K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y)
      + ‖h y - K (x, y)‖) := by
    refine integral_mono hh.norm (hKs.re.add hdiff) (fun y => ?_)
    have e : (‖h y‖ : ℝ) = RCLike.re (h y * sg (h : (Fin d → ℝ) → 𝕜) y) := by
      rw [sg_mul]; simp
    have e2 : h y * sg (h : (Fin d → ℝ) → 𝕜) y = K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y
        + (h y - K (x, y)) * sg (h : (Fin d → ℝ) → 𝕜) y := by ring
    show ‖h y‖ ≤ RCLike.re (K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y) + ‖h y - K (x, y)‖
    rw [e, e2, map_add]
    have e3 : RCLike.re ((h y - K (x, y)) * sg (h : (Fin d → ℝ) → 𝕜) y) ≤ ‖h y - K (x, y)‖ :=
      calc RCLike.re ((h y - K (x, y)) * sg (h : (Fin d → ℝ) → 𝕜) y)
          ≤ ‖(h y - K (x, y)) * sg (h : (Fin d → ℝ) → 𝕜) y‖ := RCLike.re_le_norm _
        _ = ‖h y - K (x, y)‖ * ‖sg (h : (Fin d → ℝ) → 𝕜) y‖ := norm_mul _ _
        _ ≤ ‖h y - K (x, y)‖ * 1 :=
            mul_le_mul_of_nonneg_left (sg_norm _ _) (norm_nonneg _)
        _ = ‖h y - K (x, y)‖ := mul_one _
    linarith
  have hC : ∫ y, (RCLike.re (K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y) + ‖h y - K (x, y)‖)
      = (∫ y, RCLike.re (K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y)) + ∫ y, ‖h y - K (x, y)‖ :=
    integral_add hKs.re hdiff
  have hD : (∫ y, RCLike.re (K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y)) ≤ ‖T‖ := by
    rw [integral_re hKs]
    refine (RCLike.re_le_norm _).trans ?_
    have e : ∫ y, K (x, y) * sg (h : (Fin d → ℝ) → 𝕜) y
        = ∫ y, K (x, y) * (hmem h).toLp _ y := by
      apply integral_congr_ae
      filter_upwards [hco] with y hy
      rw [hy]
    rw [e, ← hTx]
    exact hbd
  have hE : ∫ y, ‖h y - K (x, y)‖ = ‖h - hkx.toL1 _‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub h (hkx.toL1 _), hkx.coeFn_toL1] with y h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hF : ‖hkx.toL1 (fun y => K (x, y))‖ ≤ ‖h‖ + ‖hkx.toL1 (fun y => K (x, y)) - h‖ :=
    norm_le_norm_add_norm_sub' _ _
  rw [dist_eq_norm] at hdist
  rw [norm_sub_rev] at hE
  linarith
