import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2
import Mathlib

/-!
# A single sequence of logarithmic moments for the completed Hasse–Weil function

The conformal coordinate `z=(s-2)/(s+1)` maps the half-plane `Re(s)>1/2` to the
unit disk. Its inverse sends zero to 2, inside the half-plane of absolute convergence.
The Taylor coefficients there therefore use only the defining Euler coefficients.

H1 bounds the abscissa of absolute convergence by 3/2. H2 bounds the signed
combinations of logarithmic moments at 2 that give the Taylor coefficients in the
new coordinate. The expression for every coefficient follows from the chain rule of
Faà di Bruno. For a positive order k the derivative of the inverse chart at zero is
3 times k!, and the kth derivative of a Dirichlet series at 2 is (-1)^k times
its kth logarithmic moment. The majorant in H2 tests every radius below one.

The resulting power series gives an analytic function throughout the required half-plane.
It agrees with the Euler series near 2, hence throughout the original region by the
identity theorem. Multiplying by the archimedean factor restores the normalization
in the parent step. The converse uses Taylor's theorem on the disk to prove the same
moment estimate from any such continuation, assuming H1.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1
open Complex Filter Set
open scoped Topology NNReal ENNReal ContDiff

lemma chart_den {s : ℂ} (hs : 1/2 < s.re) : s+1 ≠ 0 := by
  intro eq
  have := congrArg Complex.re eq
  simp at this
  linarith

lemma chart_norm {s : ℂ} (hs : 1/2 < s.re) : ‖(s-2)/(s+1)‖ < 1 := by
  have sq : ‖s-2‖^2 < ‖s+1‖^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (chart_den hs))]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq

lemma chart_inverse {s : ℂ} (hs : s+1 ≠ 0) :
    (2+(s-2)/(s+1))/(1-(s-2)/(s+1)) = s := by
  have den : 1-(s-2)/(s+1) = 3/(s+1) := by field_simp; ring
  rw [den,div_eq_iff (div_ne_zero (by norm_num) hs)]
  field_simp
  ring

/-- The chart uses only the germ at 2. The larger disk is reached by estimating its Taylor coefficients. -/
theorem extend (f : ℂ → ℂ)
    (right : AnalyticOnNhd ℂ f {s : ℂ | 3/2 < s.re})
    (growth : ∀ r : ℝ≥0, r < 1 →
      Summable fun m : ℕ => ‖iteratedDeriv m (fun z : ℂ => f ((2+z)/(1-z))) 0 / m.factorial‖ * (r:ℝ)^m) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {s : ℂ | 1/2 < s.re} ∧
       ∀ s : ℂ, 3/2 < s.re → g s = f s := by
  let back := fun z : ℂ => (2+z)/(1-z)
  let chart := fun s : ℂ => (s-2)/(s+1)
  let c := fun m : ℕ => iteratedDeriv m (fun z => f (back z)) 0 / m.factorial
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let g := fun s => p.sum (chart s)
  have b0 : back 0 = 2 := by norm_num [back]
  have a0 : AnalyticAt ℂ back 0 := by
    dsimp [back]
    fun_prop (disch := norm_num)
  have f0 : AnalyticAt ℂ (fun z => f (back z)) 0 := by
    apply AnalyticAt.comp _ a0
    apply right
    change (3:ℝ)/2 < (back 0).re
    rw [b0]
    norm_num
  have power : HasFPowerSeriesAt (fun z => f (back z)) p 0 := f0.hasFPowerSeriesAt
  have germ : p.sum =ᶠ[𝓝 0] fun z => f (back z) := by
    filter_upwards [power.eventually_hasSum] with z hz
    simpa only [FormalMultilinearSeries.sum,zero_add] using hz.tsum_eq
  have ac {s : ℂ} (hs : 1/2<s.re) : AnalyticAt ℂ chart s := by
    dsimp [chart]
    fun_prop (disch := exact chart_den hs)
  have ag : AnalyticOnNhd ℂ g {s : ℂ | 1/2 < s.re} := by
    intro s hs
    have hnorm : ‖chart s‖₊ < 1 := by exact_mod_cast chart_norm hs
    obtain ⟨r,hr,hr1⟩ := exists_between hnorm
    have hrad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable (by
      simpa only [p,FormalMultilinearSeries.ofScalars_norm,c,back] using growth r hr1)
    change AnalyticAt ℂ (p.sum ∘ chart) s
    apply AnalyticAt.comp (g:=p.sum) _ (ac hs)
    apply p.analyticOnNhd
    rw [Metric.mem_eball,edist_eq_enorm_sub,sub_zero]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hr) hrad
  have h2 : (1:ℝ)/2 < (2:ℂ).re := by norm_num
  have tend : Tendsto chart (𝓝 (2:ℂ)) (𝓝 0) := by
    simpa [chart] using (ac h2).continuousAt.tendsto
  have nearn : g =ᶠ[𝓝 (2:ℂ)] f := by
    have sden : ∀ᶠ s : ℂ in 𝓝 2, s+1 ≠ 0 :=
      ((continuous_id.add continuous_const).continuousAt.eventually_ne (by norm_num : (2:ℂ)+1 ≠ 0))
    filter_upwards [tend.eventually germ,sden] with s he hn
    exact he.trans (congrArg f (chart_inverse hn))
  have small : {s : ℂ | 3/2 < s.re} ⊆ {s : ℂ | 1/2 < s.re} := fun s hs =>
    lt_trans (by norm_num : (1:ℝ)/2 < 3/2) hs
  have agree := (ag.mono small).eqOn_of_preconnected_of_eventuallyEq right
    (convex_halfSpace_re_gt _).isPreconnected (by norm_num : (2:ℂ) ∈ {s : ℂ | 3/2 < s.re}) nearn
  exact ⟨g,ag,fun _ hs => agree hs⟩


lemma inverse_derivative (n : ℕ) : iteratedDeriv n (fun z : ℂ => (1-z)⁻¹) 0 = n.factorial := by
  have h : HasFPowerSeriesAt (fun z : ℂ => (1-z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (fun _ => (1:ℂ))) 0 := by
    simpa only [Ring.inverse_eq_inv,formalMultilinearSeries_geometric_eq_ofScalars] using
      (hasFPowerSeriesOnBall_inverse_one_sub ℂ ℂ).hasFPowerSeriesAt
  have eq := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have coeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) eq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at coeff
  simpa only [one_mul] using (div_eq_iff (by exact_mod_cast n.factorial_ne_zero)).mp coeff.symm

lemma back_derivative {n : ℕ} (pos : 0<n) :
    iteratedDeriv n (fun z : ℂ => (2+z)/(1-z)) 0 = 3*n.factorial := by
  have near : (fun z : ℂ => (2+z)/(1-z)) =ᶠ[𝓝 0] fun z => -1 + 3*(1-z)⁻¹ := by
    have ne : ∀ᶠ z : ℂ in 𝓝 0, 1-z ≠ 0 :=
      ((continuous_const.sub continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)-0 ≠ 0))
    filter_upwards [ne] with z hz
    field_simp [hz]
    ring
  rw [near.iteratedDeriv_eq n, iteratedDeriv_const_add pos,
    iteratedDeriv_const_mul_field, inverse_derivative]

/-- Each Cayley derivative is a finite combination of ordinary logarithmic moments of the original Dirichlet coefficients at 2. -/
theorem moment_identity (a : ℕ → ℂ) (h : LSeries.abscissaOfAbsConv a < ((2:ℝ):EReal)) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => LSeries a ((2+z)/(1-z))) 0 =
      ∑ c : OrderedFinpartition m, (-1:ℂ)^c.length * LSeries (LSeries.logMul^[c.length] a) 2 *
          ∏ j, (3:ℂ)*(c.partSize j).factorial := by
  let back := fun z : ℂ => (2+z)/(1-z)
  have b0 : back 0 = 2 := by norm_num [back]
  have analytic_back : AnalyticAt ℂ back 0 := by
    dsimp [back]
    fun_prop (disch := norm_num)
  have analytic_l : AnalyticAt ℂ (LSeries a) (back 0) := by
    apply LSeries_analyticOnNhd
    change LSeries.abscissaOfAbsConv a < ((back 0).re : EReal)
    rw [b0]
    simpa using h
  change iteratedDeriv m (LSeries a ∘ back) 0 = _
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (n:=(m:ℕ∞ω)) analytic_l.contDiffAt
      analytic_back.contDiffAt le_rfl]
  apply Finset.sum_congr rfl
  intro c _
  rw [b0,LSeries_iteratedDeriv _ (by simpa using h)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact back_derivative (c.partSize_pos j)


lemma back_den {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro zero
  have eq : z=1 := (sub_eq_zero.mp zero).symm
  simp [eq] at hz

lemma back_halfplane {z : ℂ} (hz : ‖z‖ < 1) : (1:ℝ)/2 < ((2+z)/(1-z)).re := by
  let s := (2+z)/(1-z)
  have nz := back_den hz
  have plus : s+1 = 3/(1-z) := by dsimp [s]; field_simp; ring
  have ns : s+1 ≠ 0 := plus ▸ div_ne_zero (by norm_num) nz
  have inv : (s-2)/(s+1) = z := by
    rw [div_eq_iff ns]
    dsimp [s]
    field_simp
    ring
  have bound : ‖(s-2)/(s+1)‖<1 := inv ▸ hz
  rw [norm_div, div_lt_one (norm_pos_iff.mpr ns)] at bound
  have sq := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bound
  simp [Complex.sq_norm,Complex.normSq_apply] at sq
  change (1:ℝ)/2 < s.re
  linarith

/-- A continuation forces precisely the coefficient growth used to construct it. -/
theorem necessary_growth (f g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g {s : ℂ | 1/2<s.re})
    (agree : ∀s : ℂ, 3/2<s.re → g s=f s)
    (r : ℝ≥0) (hr : r<1) :
    Summable fun m : ℕ => ‖iteratedDeriv m (fun z : ℂ => f ((2+z)/(1-z))) 0 / m.factorial‖ * (r:ℝ)^m := by
  let back := fun z : ℂ => (2+z)/(1-z)
  have diff : DifferentiableOn ℂ (g ∘ back) (Metric.ball 0 1) := by
    intro z hz
    have hnorm : ‖z‖<1 := by simpa using hz
    have a : AnalyticAt ℂ back z := by
      dsimp [back]
      fun_prop (disch := exact back_den hnorm)
    exact ((hg (back z) (back_halfplane hnorm)).comp a).differentiableAt.differentiableWithinAt
  have ab : AnalyticAt ℂ back 0 := by dsimp [back]; fun_prop (disch := norm_num)
  have right : ∀ᶠ s : ℂ in 𝓝 (2:ℂ), 3/2<s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have tend : Tendsto back (𝓝 0) (𝓝 (2:ℂ)) := by simpa [back] using ab.continuousAt.tendsto
  have eq : (g ∘ back) =ᶠ[𝓝 0] (fun z => f (back z)) := by
    filter_upwards [tend.eventually right] with z hz
    exact agree _ hz
  have radius : (r:ℂ) ∈ Metric.ball 0 1 := by
    simp only [Metric.mem_ball,dist_zero_right, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg]
    exact hr
  have series := (Complex.hasSum_taylorSeries_on_ball diff radius).summable.norm
  apply series.congr
  intro m
  rw [smul_eq_mul,smul_eq_mul,sub_zero,norm_mul,norm_inv,norm_mul,norm_pow,eq.iteratedDeriv_eq m,
    norm_div,div_eq_mul_inv]
  simp [back,mul_comm,mul_left_comm]


private lemma gamma_nonzero {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (by simp [Real.pi_ne_zero]) (Complex.Gamma_ne_zero_of_re_pos hs)

private lemma gamma_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gammaℂ s := by
  have h := (Complex.differentiable_Gammaℂ_inv.analyticAt s).inv (inv_ne_zero (gamma_nonzero hs))
  change AnalyticAt ℂ (fun t => ((Complex.Gammaℂ t)⁻¹)⁻¹) s at h
  simpa only [inv_inv] using h

/-- Absolute convergence follows from Euler coefficient bounds and yields analyticity in the original domain. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    LSeries.abscissaOfAbsConv (fun n : ℕ => (E.LFunction n : ℂ)) ≤ ((3/2 : ℝ) : EReal)

/-- A subexponential growth condition on finite combinations of logarithmic moments at 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    ∀ r : ℝ≥0, r < 1 → Summable fun m : ℕ =>
      ‖(∑ c : OrderedFinpartition m, (-1:ℂ)^c.length *
        LSeries (LSeries.logMul^[c.length] (fun n : ℕ => (E.LFunction n : ℂ))) 2 *
        ∏ j, (3:ℂ)*(c.partSize j).factorial) / m.factorial‖ * (r:ℝ)^m

/-- Under the absolute-convergence bound, the proposed continuation forces the signed moment estimate. -/
theorem necessary (coeff : H1) (continuation : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H2) : H2 := by
  intro K _ _ _ E _ degree r hr
  let a := fun n : ℕ => (E.LFunction n : ℂ)
  have ab : LSeries.abscissaOfAbsConv a ≤ ((3/2:ℝ):EReal) := coeff K E degree
  have at_two : LSeries.abscissaOfAbsConv a < ((2:ℝ):EReal) :=
    ab.trans_lt (EReal.coe_lt_coe (by norm_num))
  obtain ⟨F,hF,matching⟩ := continuation K E degree
  let d := Module.finrank ℚ K
  let g := fun s => F s * ((Complex.Gammaℂ s)⁻¹)^d
  have hg : AnalyticOnNhd ℂ g {s : ℂ | 1/2 < s.re} := fun s hs =>
    (hF s hs).fun_mul ((Complex.differentiable_Gammaℂ_inv.analyticAt s).fun_pow d)
  have eq : ∀ s : ℂ, 3/2 < s.re → g s = LSeries a s := matching
  have estimate := necessary_growth (LSeries a) g hg eq r hr
  simp_rw [moment_identity a at_two] at estimate
  exact estimate

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H2 := by
  intro coeff estimate K _ _ _ E _ degree
  let a := fun n : ℕ => (E.LFunction n : ℂ)
  have ab : LSeries.abscissaOfAbsConv a ≤ ((3/2:ℝ):EReal) := coeff K E degree
  have at_two : LSeries.abscissaOfAbsConv a < ((2:ℝ):EReal) :=
    ab.trans_lt (EReal.coe_lt_coe (by norm_num))
  have right : AnalyticOnNhd ℂ (LSeries a) {s : ℂ | 3/2 < s.re} :=
    (LSeries_analyticOnNhd a).mono (fun s hs => ab.trans_lt (EReal.coe_lt_coe hs))
  obtain ⟨g,hg,agree⟩ := extend (LSeries a) right (by
    intro r hr
    simp_rw [moment_identity a at_two]
    exact estimate K E degree r hr)
  let d := Module.finrank ℚ K
  refine ⟨fun s => g s * Complex.Gammaℂ s ^ d, ?_, ?_⟩
  · intro s hs
    have pos : 0 < s.re := lt_trans (by norm_num : (0:ℝ)<1/2) hs
    exact (hg s hs).fun_mul ((gamma_analytic pos).fun_pow d)
  · intro s hs
    have pos : 0 < s.re := lt_trans (by norm_num : (0:ℝ)<3/2) hs
    change g s * (Complex.Gammaℂ s)^d * ((Complex.Gammaℂ s)⁻¹)^d = LSeries a s
    rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero d (gamma_nonzero pos)),mul_one,agree s hs]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1

