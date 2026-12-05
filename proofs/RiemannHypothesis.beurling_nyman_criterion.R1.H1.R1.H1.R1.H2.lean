import OMAReductions.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1_H1_R1
import Mathlib

/-! # Half-line L² error and first-moment bound -/

open RiemannHypothesis MeasureTheory Set Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_RiemannHypothesis_beurling_nyman_criterion_R1_H1_R1_H1_R1.H2 := by
  intro n c
  dsimp only
  let θ (i : Fin n) : ℝ := 1 / ((i.val : ℝ) + 1)
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν := volume.restrict (Ioc (1 : ℝ) 2)
  let ρ := volume.restrict (Ioi (0 : ℝ))
  let one := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)
  let f (x : ℝ) := ∑ i, c i * fractScalarInv (θ i) x
  let g (x : ℝ) := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x - f x
  let y := fractScalarInvSumL2 n c θ
  let m := ∑ i, c i * θ i
  let E := eLpNorm g 2 ρ
  intro (hE : E ≠ ⊤)
  have hp : ∀ᵐ x ∂μ, ∀ i : Fin n,
      (c i • (fractScalarInv_memLp2 (θ i)).toLp (fractScalarInv (θ i))) x = c i * fractScalarInv (θ i) x := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Lp.coeFn_smul (c i) ((fractScalarInv_memLp2 (θ i)).toLp (fractScalarInv (θ i))),
      (fractScalarInv_memLp2 (θ i)).coeFn_toLp] with x hs ht
    simp [hs, ht]
  have hy : (y : ℝ → ℝ) =ᵐ[μ] f :=
    (Lp.coeFn_fun_finsetSum Finset.univ _).trans (hp.mono fun x hx => Finset.sum_congr rfl fun i _ => hx i)
  have hone : (one : ℝ → ℝ) =ᵐ[μ] (Ioc (0 : ℝ) 1).indicator (fun _ => 1) := by
    have hc := indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ univ) (c := (1 : ℝ))
    filter_upwards [hc, ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hx'
    simpa [one, indicator_of_mem hx'] using hx
  have hloc : dist one y ≤ E.toReal := by
    rw [Lp.dist_edist, Lp.edist_def, eLpNorm_congr_ae (hone.sub hy)]
    exact ENNReal.toReal_mono hE (eLpNorm_mono_measure g (Measure.restrict_mono_set volume fun _ h => h.1))
  have hab : eLpNorm (fun _ : ℝ => |m| / 2) 2 ν ≤ E := by
    refine (eLpNorm_mono_ae ?_).trans
      (eLpNorm_mono_measure g (Measure.restrict_mono_set volume fun _ h => zero_lt_one.trans h.1))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hf (i : Fin n) : fractScalarInv (θ i) x = θ i / x :=
      Int.fract_eq_self.mpr ⟨by dsimp [θ]; positivity, (div_lt_one hx0).2
        (((div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i.val])).trans_lt hx.1)⟩
    have hg : g x = -(m / x) := by
      simp [g, f, m, indicator_of_notMem (fun h : x ∈ Ioc 0 1 => hx.1.not_ge h.2),
        hf, ← mul_div_assoc, ← Finset.sum_div]
    rw [Real.norm_of_nonneg (by positivity), hg, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hx0]
    exact div_le_div_of_nonneg_left (abs_nonneg m) hx0 hx.2
  have hv : ν univ = 1 := by norm_num [ν, Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [eLpNorm_const' _ (by norm_num) (by simp), hv, ENNReal.one_rpow, mul_one,
    Real.enorm_eq_ofReal (by positivity)] at hab
  have hr := ENNReal.toReal_mono hE hab
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  linarith
