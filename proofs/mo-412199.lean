import OMAStatements.S_mo_412199

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology

namespace OMA.S_mo_412199

namespace LogarithmicTail

noncomputable def radialDensity (α b x : ℝ) : ℝ :=
  x ^ (-α-1) * (Real.log x * (Real.log x+b))

private theorem derivative_neg_tailPrimitive {α b x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun y => -tailPrimitive α b y) (radialDensity α b x) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := -α) (Or.inl hx.ne')
  have h := ((hp.div_const α).mul (((((hlog.pow 2).add (hlog.const_mul (b+2/α))).add_const (b/α)).add_const (2/α^2)))).neg
  refine h.congr_deriv ?_
  unfold radialDensity
  have hr : x ^ (-α-1) * x = x ^ (-α) := by
    rw [← Real.rpow_add_one hx.ne']
    congr 1
    ring
  dsimp
  rw [← hr]
  field_simp [hx.ne',hα.ne']
  ring

private theorem tailPrimitive_tendsto_zero {α : ℝ} (b : ℝ) (hα : 0 < α) :
    Tendsto (tailPrimitive α b) atTop (𝓝 0) := by
  have h0 := tendsto_rpow_neg_atTop hα
  have h1 : Tendsto (fun x : ℝ => x ^ (-α)*Real.log x) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.rpow_neg hx.le, div_eq_mul_inv, mul_comm]
  have h2 : Tendsto (fun x : ℝ => x ^ (-α)*(Real.log x)^2) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop 2 hα).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.rpow_neg hx.le, div_eq_mul_inv, Real.rpow_two, mul_comm]
  have h := ((h2.add (h1.const_mul (b+2/α))).add (h0.const_mul (b/α+2/α^2))).div_const α
  have heq : tailPrimitive α b = fun x =>
      (x ^ (-α)*(Real.log x)^2+(b+2/α)*(x ^ (-α)*Real.log x)+
        (b/α+2/α^2)*x ^ (-α))/α := by
    funext x
    unfold tailPrimitive
    ring
  rw [heq]
  simpa only [mul_zero,add_zero,zero_div] using h

private theorem radialDensity_nonneg {α b L x : ℝ} (hL : 1 ≤ L)
    (hb : 0 ≤ Real.log L+b) (hx : L ≤ x) : 0 ≤ radialDensity α b x := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hlog := Real.log_le_log hp hx
  unfold radialDensity
  exact mul_nonneg (Real.rpow_nonneg (hp.trans_le hx).le _)
    (mul_nonneg (Real.log_nonneg (hL.trans hx)) (by linarith))

private theorem tail_integrable_and_value {α b L : ℝ} (hα : 0 < α) (hL : 1 ≤ L)
    (hb : 0 ≤ Real.log L+b) :
    IntegrableOn (radialDensity α b) (Ioi L) ∧
      (∫ x in Ioi L, radialDensity α b x) = tailPrimitive α b L := by
  have hd : ∀ x ∈ Ici L, HasDerivAt (fun y => -tailPrimitive α b y) (radialDensity α b x) x :=
    fun _ hx => derivative_neg_tailPrimitive hα (zero_lt_one.trans_le (hL.trans hx))
  have hn : ∀ x ∈ Ioi L, 0 ≤ radialDensity α b x := fun _ hx =>
    radialDensity_nonneg hL hb (mem_Ioi.mp hx).le
  have ht : Tendsto (fun y => -tailPrimitive α b y) atTop (𝓝 0) := by
    simpa using (tailPrimitive_tendsto_zero b hα).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht

private theorem lintegral_radial_tail {α b L : ℝ} (hα : 0 < α) (hL : 1 ≤ L)
    (hb : 0 ≤ Real.log L+b) :
    (∫⁻ x in Ioi L, ENNReal.ofReal (radialDensity α b x)) =
      ENNReal.ofReal (tailPrimitive α b L) := by
  rcases tail_integrable_and_value hα hL hb with ⟨hi,hv⟩
  rw [← hv, ofReal_integral_eq_lintegral_ofReal hi]
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall fun _ hx => radialDensity_nonneg hL hb (mem_Ioi.mp hx).le)

end LogarithmicTail

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace LogarithmicWedge

private noncomputable abbrev mass : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

/-- The diagonal has product Lebesgue measure zero. -/
private theorem off_diagonal : ∀ᵐ z ∂mass, (z : ℝ × ℝ).1 ≠ z.2 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 <| Filter.Eventually.of_forall fun x => ?_
  exact (volume.ae_ne x).mono fun y hy => fun he => hy he.symm

private theorem ordered_half (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (hs : ∀ x y, f (x,y) = f (y,x)) :
    (∫⁻ z, f z ∂mass) = (2:ℝ≥0∞) * ∫⁻ z, (if z.2 < z.1 then f z else 0) ∂mass := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun z => if z.2 < z.1 then f z else 0
  have hg : Measurable g := hf.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  change _ = (2:ℝ≥0∞) * ∫⁻ z, g z ∂mass
  have hm : Measurable (fun z : ℝ × ℝ => g z.swap) := hg.comp measurable_swap
  calc
    _ = ∫⁻ z, g z.swap + g z ∂mass := by
      apply lintegral_congr_ae
      filter_upwards [off_diagonal] with z hz
      rcases z with ⟨x,y⟩
      dsimp [g] at hz ⊢
      rcases lt_or_gt_of_ne hz with h | h
      · rw [if_pos h, if_neg h.not_gt, add_zero, hs]
      · rw [if_neg h.not_gt, if_pos h, zero_add]
    _ = _ := by
      rw [lintegral_add_left hm, lintegral_prod_swap g, two_mul]

private theorem positive_scale (f : ℝ → ℝ≥0∞) (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y, f y) = ∫⁻ t, ENNReal.ofReal r * f (r*t) := by
  have hm : Measurable (fun t => f (r*t)) := hf.comp (measurable_const_mul r)
  have hscale : ENNReal.ofReal r • Measure.map (r * ·) volume = volume := by
    simpa only [abs_of_pos hr] using Real.smul_map_volume_mul_left hr.ne'
  rw [lintegral_const_mul _ hm, ← lintegral_map hf (measurable_const_mul r)]
  change _ = ENNReal.ofReal r • (∫⁻ y, f y ∂Measure.map (r * ·) volume)
  rw [← lintegral_smul_measure, hscale]

private theorem ordered_ratio (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (hzero : ∀ x y : ℝ, x < 1 → f (x,y) = 0)
    (hzero' : ∀ x y : ℝ, y < 1 → f (x,y) = 0) :
    (∫⁻ z, (if z.2 < z.1 then f z else 0) ∂mass) =
      ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ x, ENNReal.ofReal x * f (x,x*t) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun z => if z.2 < z.1 then f z else 0
  let h : ℝ × ℝ → ℝ≥0∞ := fun z =>
    if z.2 ∈ Ioo (0:ℝ) 1 then ENNReal.ofReal z.1 * f (z.1,z.1*z.2) else 0
  have hg : Measurable g := hf.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hh : Measurable h :=
    (ENNReal.measurable_ofReal.comp measurable_fst |>.mul
      (hf.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))).ite
        (measurable_snd measurableSet_Ioo) measurable_const
  calc
    (∫⁻ z, g z ∂mass) = ∫⁻ x, ∫⁻ y, g (x,y) := lintegral_prod g hg.aemeasurable
    _ = ∫⁻ x, ∫⁻ t, h (x,t) := by
      apply lintegral_congr
      intro x
      by_cases hx : 0 < x
      · rw [positive_scale (fun y => g (x,y)) (hg.comp (by fun_prop)) hx]
        apply lintegral_congr
        intro t
        dsimp [g,h]
        by_cases ht : 0 < t
        · have e : x*t < x ↔ t < 1 := by
            simpa only [mul_one] using (mul_lt_mul_iff_right₀ hx : x*t < x*1 ↔ t < 1)
          simp [e,mem_Ioo,ht,mul_ite]
        · have hlt : x*t < 1 := lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt ht)) zero_lt_one
          simp [hzero' _ _ hlt, mem_Ioo, ht]
      · have hx' : x < 1 := (le_of_not_gt hx).trans_lt zero_lt_one
        simp [g,h,hzero _ _ hx']
    _ = ∫⁻ t, ∫⁻ x, h (x,t) :=
      (lintegral_prod h hh.aemeasurable).symm.trans (lintegral_prod_symm h hh.aemeasurable)
    _ = ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ x, ENNReal.ofReal x * f (x,x*t) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Ioo (0:ℝ) 1
      · rw [indicator_of_mem ht]
        simp [h, show 0 < t ∧ t < 1 from ht]
      · rw [indicator_of_notMem ht]
        simp [h, show ¬ (0 < t ∧ t < 1) from ht]

end LogarithmicWedge

namespace LogarithmicTail

def pieceSupport (L : ℝ) (U : Option ℝ) : Set ℝ := U.elim (Ioi L) (Ioo L)

/-- The nonnegative integrand on the interior of a radial piece. -/
noncomputable def pieceDensity (α b c L : ℝ) (U : Option ℝ) (x : ℝ) : ℝ≥0∞ :=
  (pieceSupport L U).indicator (fun y => ENNReal.ofReal (radialDensity α b y / c)) x

private theorem measurable_pieceDensity (α b c L : ℝ) (U : Option ℝ) :
    Measurable (pieceDensity α b c L U) := by
  have h : Measurable (fun x => ENNReal.ofReal (radialDensity α b x / c)) := by
    unfold radialDensity
    fun_prop
  apply h.indicator
  cases U with
  | none => exact measurableSet_Ioi
  | some u => exact measurableSet_Ioo

private theorem lintegral_pieceDensity {α b c L : ℝ} (hα : 0 < α) (hc : 0 < c) (hL : 1 ≤ L)
    (hb : 0 ≤ Real.log L+b) (U : Option ℝ) :
    (∫⁻ x, pieceDensity α b c L U x) = pieceValue α b c L U := by
  rcases tail_integrable_and_value hα hL hb with ⟨hi,hv⟩
  cases U with
  | none =>
    simp only [pieceDensity, pieceSupport, pieceValue, Option.elim]
    rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_div, hv]
    · exact hi.div_const c
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr <| Filter.Eventually.of_forall fun x hx =>
        div_nonneg (radialDensity_nonneg hL hb (mem_Ioi.mp hx).le) hc.le
  | some u =>
    simp only [pieceDensity, pieceSupport, pieceValue, Option.elim]
    by_cases h : L < u
    · rw [if_pos h]
      rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -tailPrimitive α b x)]
        · congr 1
          ring
        · intro x hx
          rw [uIcc_of_le h.le] at hx
          exact derivative_neg_tailPrimitive hα (zero_lt_one.trans_le (hL.trans hx.1))
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr
            (hi.mono_set fun _ hx => hx.1)
      · exact (hi.mono_set fun _ hx => hx.1).div_const c
      · exact (ae_restrict_iff' measurableSet_Ioo).mpr <| Filter.Eventually.of_forall fun x hx =>
          div_nonneg (radialDensity_nonneg hL hb hx.1.le) hc.le
    · rw [if_neg h, lintegral_indicator measurableSet_Ioo, Ioo_eq_empty h]
      simp

end LogarithmicTail

namespace FourLogIntegrals

open LogarithmicTail

private theorem measurable_denominator (shape : Shape) :
    Measurable (fun z : ℝ × ℝ => denominator shape z.1 z.2) := by
  cases shape <;> unfold denominator factor <;> fun_prop

private theorem measurable_integrand (shape : Shape) (R : ℝ) : Measurable (integrand shape R) := by
  have hd := measurable_denominator shape
  exact (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp measurable_fst).mul
    (Real.measurable_log.comp measurable_snd) |>.div hd)).ite
      ((measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_const hd)))
      measurable_const

private theorem symmetric_integrand (shape : Shape) (R x y : ℝ) :
    integrand shape R (x,y) = integrand shape R (y,x) := by
  have h : denominator shape x y = denominator shape y x := by
    cases shape <;> simp [denominator, factor, mul_comm, max_comm, add_comm, abs_sub_comm]
  simp [integrand,h,and_left_comm,mul_comm]

private theorem inv_t_ge_one {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 1 ≤ t⁻¹ := by
  rw [← one_div, le_div_iff₀ ht.1, one_mul]
  exact ht.2.le

private theorem log_lower_nonneg {t L : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hL : t⁻¹ ≤ L) :
    0 ≤ Real.log L+Real.log t := by
  have hp := inv_pos.mpr ht.1
  have H := Real.log_le_log hp hL
  rw [Real.log_inv] at H
  linarith

noncomputable def rawPiece (t R d c L : ℝ) (U : Option ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact if x ∈ pieceSupport L U ∧ R < c*x^d then
    ENNReal.ofReal (x*Real.log x*Real.log (x*t)/(c*x^d)) else 0

private theorem mem_pieceSupport_lower {x L : ℝ} {U : Option ℝ} (h : x ∈ pieceSupport L U) : L < x := by
  cases U with
  | none => exact h
  | some u => exact h.1

private theorem rawPiece_eq_pieceDensity {t R d c L : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hd : 0 < d) (hc : 0 < c) (hL : 0 < L) (U : Option ℝ) (x : ℝ) :
    rawPiece t R d c L U x = pieceDensity (d-2) (Real.log t) c (threshold d c R L) U x := by
  classical
  by_cases hx : 0 < x
  · have hcut : (R/c)^(d⁻¹) < x ↔ R < c*x^d := by
      rw [Real.rpow_inv_lt_iff_of_pos (div_pos hR hc).le hx.le hd, div_lt_iff₀ hc, mul_comm]
    have he : x ∈ pieceSupport (threshold d c R L) U ↔
        x ∈ pieceSupport L U ∧ R < c*x^d := by
      cases U <;> simp only [pieceSupport,Option.elim,mem_Ioi,mem_Ioo,threshold,max_lt_iff,hcut]; tauto
    unfold rawPiece pieceDensity
    by_cases h : x ∈ pieceSupport (threshold d c R L) U
    · rw [indicator_of_mem h, if_pos (he.mp h)]
      apply congrArg ENNReal.ofReal
      have hxp := (Real.rpow_pos_of_pos hx d).ne'
      have hp : x ^ (-(d-2)-1) * x ^ d = x := by
        rw [← Real.rpow_add hx,show -(d-2)-1+d = 1 by ring,Real.rpow_one]
      have hp' : x/(x^d) = x^(-(d-2)-1) := (div_eq_iff hxp).mpr hp.symm
      rw [Real.log_mul hx.ne' ht.ne',radialDensity,mul_comm c,← div_div]
      have hf : x*Real.log x*(Real.log x+Real.log t)/(x^d) =
          (x/(x^d))*(Real.log x*(Real.log x+Real.log t)) := by ring
      rw [hf,hp']
    · rw [indicator_of_notMem h,if_neg (mt he.mpr h)]
  · have h₀ : x ∉ pieceSupport L U := fun h => hx (hL.trans (mem_pieceSupport_lower h))
    have h₁ : x ∉ pieceSupport (threshold d c R L) U := fun h =>
      hx (hL.trans (lt_of_le_of_lt (le_max_left _ _) (mem_pieceSupport_lower h)))
    simp [rawPiece,pieceDensity,h₀,h₁]

private theorem integrate_rawPiece {t R d c L : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hR : 0 < R)
    (hd : 2 < d) (hc : 0 < c) (hL : t⁻¹ ≤ L) (U : Option ℝ) :
    (∫⁻ x, rawPiece t R d c L U x) = contribution t R d c L U := by
  have hL' := hL.trans (le_max_left L ((R/c)^(d⁻¹)))
  simp_rw [rawPiece_eq_pieceDensity ht.1 hR (by linarith : 0 < d) hc (lt_of_lt_of_le (inv_pos.mpr ht.1) hL)]
  exact lintegral_pieceDensity (sub_pos.mpr hd) hc ((inv_t_ge_one ht).trans hL')
    (log_lower_nonneg ht hL') U

end FourLogIntegrals

namespace FourLogIntegrals

open LogarithmicTail

noncomputable def rayDensity (shape : Shape) (R t x : ℝ) : ℝ≥0∞ :=
  if t⁻¹ < x ∧ R < denominator shape x (x*t) then
    ENNReal.ofReal (x*Real.log x*Real.log (x*t)/denominator shape x (x*t)) else 0

private theorem source_along_ray (shape : Shape) (R : ℝ) {t x : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hne : x ≠ t⁻¹) :
    ENNReal.ofReal x * integrand shape R (x,x*t) = rayDensity shape R t x := by
  have hdiv : 1 ≤ x*t ↔ t⁻¹ ≤ x := by
    rw [← one_div, div_le_iff₀ ht.1]
  have he : 1 ≤ x ∧ 1 ≤ x*t ↔ t⁻¹ < x := by
    constructor
    · intro h
      exact lt_of_le_of_ne (hdiv.mp h.2) hne.symm
    · intro h
      exact ⟨(inv_t_ge_one ht).trans h.le, hdiv.mpr h.le⟩
  unfold integrand rayDensity
  dsimp only
  simp only [← and_assoc, he]
  split_ifs with h
  · have hx : 0 ≤ x := zero_le_one.trans ((inv_t_ge_one ht).trans h.1.le)
    rw [← ENNReal.ofReal_mul hx]
    congr 1
    ring
  · rw [mul_zero]

private theorem denominator_on_ray (shape : Shape) {x t : ℝ} (hx : 0 < x)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    denominator shape x (x*t) =
      match shape with
      | .maximum => t^((5:ℝ)/3) * x^((13:ℝ)/3)
      | .sum => (t^((5:ℝ)/3)*(1+t)) * x^((13:ℝ)/3)
      | .difference => (t^((5:ℝ)/3)*(1-t)) * x^((13:ℝ)/3)
      | .clippedDifference => if x < (1-t)⁻¹ then t^((5:ℝ)/3) * x^((10:ℝ)/3)
          else (t^((5:ℝ)/3)*(1-t)) * x^((13:ℝ)/3) := by
  have hbase : x^((5:ℝ)/3)* (x*t)^((5:ℝ)/3) = t^((5:ℝ)/3)*x^((10:ℝ)/3) := by
    rw [Real.mul_rpow hx.le ht.1.le,← mul_assoc,← Real.rpow_add hx,show (5:ℝ)/3+5/3=10/3 by norm_num]
    ring
  have hgapPos := mul_pos hx (sub_pos.mpr ht.2)
  have hxt : x*t < x := by linarith
  have hgap : |x-x*t| = x*(1-t) := by rw [abs_of_pos (sub_pos.mpr hxt)]; ring
  have hcut : x*(1-t) < 1 ↔ x < (1-t)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (sub_pos.mpr ht.2)]
  have hscale (k : ℝ) : t^((5:ℝ)/3)*x^((10:ℝ)/3)*(x*k) =
      (t^((5:ℝ)/3)*k)*x^((13:ℝ)/3) := by
    calc
      _ = (t^((5:ℝ)/3)*k)*(x^((10:ℝ)/3)*x) := by ring
      _ = _ := by
        rw [← Real.rpow_add_one hx.ne', show (10:ℝ)/3+1=13/3 by norm_num]
  unfold denominator
  rw [hbase]
  cases shape with
  | maximum =>
    dsimp [factor]
    rw [max_eq_left hxt.le]
    simpa only [mul_one] using hscale 1
  | sum =>
    dsimp [factor]
    rw [show x+x*t=x*(1+t) by ring]
    exact hscale (1+t)
  | difference =>
    dsimp [factor]
    rw [hgap]
    exact hscale (1-t)
  | clippedDifference =>
    dsimp [factor]
    rw [hgap]
    by_cases h : x < (1-t)⁻¹
    · rw [if_pos h,max_eq_right (hcut.mpr h).le,mul_one]
    · rw [if_neg h,max_eq_left (le_of_not_gt (mt hcut.mp h)),hscale]

private theorem ray_eq_raw (shape : Shape) (R t d c x : ℝ)
    (hden : t⁻¹ < x → denominator shape x (x*t) = c*x^d) :
    rayDensity shape R t x = rawPiece t R d c t⁻¹ none x := by
  by_cases hx : t⁻¹ < x
  · simp [rayDensity,rawPiece,pieceSupport,hx,hden hx]
  · simp [rayDensity,rawPiece,pieceSupport,hx]

private theorem ray_clip_eq_pieces {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (R : ℝ) {x : ℝ}
    (hne : x ≠ (1-t)⁻¹) : rayDensity .clippedDifference R t x =
      rawPiece t R (10/3) (t^((5:ℝ)/3)) t⁻¹ (some (1-t)⁻¹) x +
      rawPiece t R (13/3) (t^((5:ℝ)/3)*(1-t)) (max t⁻¹ (1-t)⁻¹) none x := by
  by_cases hx : t⁻¹ < x
  · have hx0 : 0 < x := (inv_pos.mpr ht.1).trans hx
    have H := denominator_on_ray .clippedDifference hx0 ht
    by_cases h : x < (1-t)⁻¹
    · have hnot := h.not_gt
      simp [rayDensity,rawPiece,pieceSupport,hx,h,hnot,H]
    · have hlt : (1-t)⁻¹ < x := lt_of_le_of_ne (le_of_not_gt h) hne.symm
      simp [rayDensity,rawPiece,pieceSupport,hx,h,hlt,H]
  · simp [rayDensity,rawPiece,pieceSupport,hx]

private theorem measurable_rawPiece {t R d c L : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hd : 0 < d) (hc : 0 < c) (hL : 0 < L) (U : Option ℝ) :
    Measurable (rawPiece t R d c L U) := by
  have h : rawPiece t R d c L U = pieceDensity (d-2) (Real.log t) c (threshold d c R L) U :=
    funext (rawPiece_eq_pieceDensity ht hR hd hc hL U)
  rw [h]
  exact measurable_pieceDensity (d-2) (Real.log t) c (threshold d c R L) U

private theorem integrate_ray (shape : Shape) {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫⁻ x, rayDensity shape R t x) = angular shape R t := by
  have hc : 0 < t^((5:ℝ)/3) := Real.rpow_pos_of_pos ht.1 _
  have hcPlus : 0 < t^((5:ℝ)/3)*(1+t) := mul_pos hc (by linarith only [ht.1])
  have hcMinus : 0 < t^((5:ℝ)/3)*(1-t) := mul_pos hc (sub_pos.mpr ht.2)
  have hL : 0 < t⁻¹ := inv_pos.mpr ht.1
  have hd : (2:ℝ) < 13/3 := by norm_num
  cases shape with
  | maximum =>
    simp_rw [ray_eq_raw .maximum R t (13/3) (t^((5:ℝ)/3)) _
      (fun hx => denominator_on_ray .maximum (hL.trans hx) ht)]
    exact integrate_rawPiece ht hR hd hc le_rfl none
  | sum =>
    simp_rw [ray_eq_raw .sum R t (13/3) (t^((5:ℝ)/3)*(1+t)) _
      (fun hx => denominator_on_ray .sum (hL.trans hx) ht)]
    exact integrate_rawPiece ht hR hd hcPlus le_rfl none
  | difference =>
    simp_rw [ray_eq_raw .difference R t (13/3) (t^((5:ℝ)/3)*(1-t)) _
      (fun hx => denominator_on_ray .difference (hL.trans hx) ht)]
    exact integrate_rawPiece ht hR hd hcMinus le_rfl none
  | clippedDifference =>
    have he := (volume.ae_ne ((1-t)⁻¹)).mono fun x hx => ray_clip_eq_pieces ht R hx
    rw [lintegral_congr_ae he, lintegral_add_left (measurable_rawPiece ht.1 hR (by norm_num) hc hL _)]
    rw [integrate_rawPiece ht hR (by norm_num : (2:ℝ)<10/3) hc le_rfl,
      integrate_rawPiece ht hR hd hcMinus (le_max_left _ _)]
    rfl

private theorem quadrature (shape : Shape) (R : ℝ) (hR : 0 < R) :
    integral shape R = (2:ℝ≥0∞) * ∫⁻ t in Ioo (0:ℝ) 1, angular shape R t := by
  unfold integral
  have hf := measurable_integrand shape R
  rw [LogarithmicWedge.ordered_half _ hf (symmetric_integrand shape R),
    LogarithmicWedge.ordered_ratio _ hf]
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    calc
      (∫⁻ x, ENNReal.ofReal x * integrand shape R (x,x*t)) = ∫⁻ x, rayDensity shape R t x :=
        lintegral_congr_ae <| (volume.ae_ne t⁻¹).mono fun _ hx => source_along_ray shape R ht hx
      _ = angular shape R t := integrate_ray shape hR ht
  · intro x y hx
    simp [integrand,hx.not_ge]
  · intro x y hy
    simp [integrand,hy.not_ge]

end FourLogIntegrals

namespace FourLogIntegrals

open LogarithmicTail

noncomputable def angularMajorant (t : ℝ) : ℝ :=
  t^(-(5:ℝ)/6) * (1-t)^(-(1:ℝ)/2)

private theorem angularMajorant_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ angularMajorant t :=
  mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)

private theorem integrable_angularMajorant :
    IntegrableOn angularMajorant (Ioo (0:ℝ) 1) := by
  have ha := (intervalIntegral.integrableOn_Ioo_rpow_iff (t := (1:ℝ)) (s := -(5:ℝ)/6) zero_lt_one).mpr (by norm_num)
  have hb : IntegrableOn (fun t : ℝ => (1-t)^(-(1:ℝ)/2)) (Ioo (0:ℝ) 1) := by
    have H := intervalIntegral.intervalIntegrable_rpow' (a := (1:ℝ)) (b := 0) (r := -(1:ℝ)/2) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (by simpa only [sub_self,sub_zero] using H.comp_sub_left (1:ℝ))
  have H := (ha.const_mul 2).add (hb.const_mul 2)
  apply H.mono'
  · apply Measurable.aestronglyMeasurable
    unfold angularMajorant
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hpos : 0 < 1-t := sub_pos.mpr ht.2
    have hta : 0 ≤ t^(-(5:ℝ)/6) := Real.rpow_nonneg ht.1.le _
    have htb : 0 ≤ (1-t)^(-(1:ℝ)/2) := Real.rpow_nonneg hpos.le _
    rw [Real.norm_of_nonneg (angularMajorant_nonneg ht)]
    change t^(-(5:ℝ)/6) * (1-t)^(-(1:ℝ)/2) ≤ 2*t^(-(5:ℝ)/6)+2*(1-t)^(-(1:ℝ)/2)
    by_cases h : t ≤ 1/2
    · have hpow := Real.rpow_le_rpow_of_exponent_ge hpos (by linarith only [ht.1])
          (show (-1:ℝ) ≤ -(1:ℝ)/2 by norm_num)
      rw [Real.rpow_neg_one] at hpow
      have hinv : (1-t)⁻¹ ≤ 2 := by rw [←one_div, div_le_iff₀ hpos]; linarith
      calc
        _ ≤ t^(-(5:ℝ)/6)*2 := mul_le_mul_of_nonneg_left (hpow.trans hinv) hta
        _ ≤ _ := by linarith
    · have hpow := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
          (show (-1:ℝ) ≤ -(5:ℝ)/6 by norm_num)
      rw [Real.rpow_neg_one] at hpow
      have hinv : t⁻¹ ≤ 2 := by rw [←one_div, div_le_iff₀ ht.1]; linarith
      calc
        _ ≤ 2*(1-t)^(-(1:ℝ)/2) := mul_le_mul_of_nonneg_right (hpow.trans hinv) htb
        _ ≤ _ := by linarith

noncomputable def radialMajorant (x : ℝ) : ℝ≥0∞ :=
  (Ioi (1:ℝ)).indicator (fun u => ENNReal.ofReal (radialDensity (1/6) 0 u)) x

private theorem measurable_radialMajorant : Measurable radialMajorant := by
  apply Measurable.indicator _ measurableSet_Ioi
  unfold radialDensity
  fun_prop

private theorem lintegral_radialMajorant : (∫⁻ x, radialMajorant x) = 432 := by
  unfold radialMajorant
  rw [lintegral_indicator measurableSet_Ioi, lintegral_radial_tail (by norm_num) le_rfl (by simp)]
  norm_num [tailPrimitive]

private theorem difference_le_denominator (shape : Shape) {x t : ℝ}
    (hx : 0 < x) (ht : t ∈ Ioo (0:ℝ) 1) :
    denominator .difference x (x*t) ≤ denominator shape x (x*t) := by
  unfold denominator
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (mul_pos hx ht.1).le _))
  have hy : 0 < x*t := mul_pos hx ht.1
  have hxy : x*t < x := by linarith only [mul_pos hx (sub_pos.mpr ht.2)]
  cases shape with
  | maximum =>
    simp only [factor, abs_of_nonneg (sub_nonneg.mpr hxy.le), max_eq_left hxy.le]
    linarith
  | sum =>
    simp only [factor, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    linarith
  | difference => exact le_rfl
  | clippedDifference => exact le_max_left _ _

private theorem ray_bound (shape : Shape) {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    rayDensity shape R t x ≤ ENNReal.ofReal ((Real.sqrt R)⁻¹ * angularMajorant t) * radialMajorant x := by
  unfold rayDensity
  split_ifs with h
  · have hx : 1 < x := lt_of_le_of_lt (inv_t_ge_one ht) h.1
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxt : x*t < x := by linarith only [mul_pos hx0 (sub_pos.mpr ht.2)]
    have hxt0 : 0 < x*t := mul_pos hx0 ht.1
    have hlog := Real.log_le_log hxt0 hxt.le
    have hxlog := Real.log_nonneg hx.le
    have hD₀ : 0 < denominator .difference x (x*t) := by
      rw [denominator_on_ray .difference hx0 ht]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (sub_pos.mpr ht.2)) (Real.rpow_pos_of_pos hx0 _)
    have hD : 0 < denominator shape x (x*t) := hR.trans h.2
    have hprod : Real.sqrt R * Real.sqrt (denominator .difference x (x*t)) ≤ denominator shape x (x*t) := by
      calc
        _ ≤ Real.sqrt (denominator shape x (x*t))*Real.sqrt (denominator shape x (x*t)) :=
          mul_le_mul (Real.sqrt_le_sqrt h.2.le) (Real.sqrt_le_sqrt (difference_le_denominator shape hx0 ht))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt hD.le
    have ht0 : 0 < 1-t := sub_pos.mpr ht.2
    have hroot : Real.sqrt (denominator .difference x (x*t)) =
        (t^((5:ℝ)/6)*(1-t)^((1:ℝ)/2))*x^((13:ℝ)/6) := by
      have htp : 0 ≤ t^((5:ℝ)/3) := Real.rpow_nonneg ht.1.le _
      rw [denominator_on_ray .difference hx0 ht, Real.sqrt_mul (mul_nonneg htp ht0.le), Real.sqrt_mul htp]
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul ht.1.le, ← Real.rpow_mul hx0.le]
      norm_num
    have hratio : x/x^((13:ℝ)/6) = x^(-(7:ℝ)/6) := by
      have H := Real.rpow_sub hx0 (1:ℝ) (13/6)
      rw [Real.rpow_one] at H
      convert H.symm using 2
      norm_num
    have halg : x*Real.log x*Real.log x/(Real.sqrt R*Real.sqrt (denominator .difference x (x*t))) =
        (Real.sqrt R)⁻¹ * angularMajorant t * radialDensity (1/6) 0 x := by
      rw [hroot]
      unfold angularMajorant radialDensity
      rw [show -(1/6:ℝ)-1 = -(7:ℝ)/6 by norm_num,←hratio,neg_div,neg_div,
        Real.rpow_neg ht.1.le,Real.rpow_neg ht0.le,add_zero]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    have hnonneg : 0 ≤ (Real.sqrt R)⁻¹ * angularMajorant t :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg R)) (angularMajorant_nonneg ht)
    rw [radialMajorant, indicator_of_mem (show x ∈ Ioi (1:ℝ) from hx), ← ENNReal.ofReal_mul hnonneg, ←halg]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (x*Real.log x*Real.log x)/denominator shape x (x*t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (mul_nonneg hx0.le hxlog)) hD.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos (Real.sqrt_pos.mpr hR) (Real.sqrt_pos.mpr hD₀)) hprod
  · exact bot_le

private theorem angular_bound (shape : Shape) {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (0:ℝ) 1) :
    angular shape R t ≤ ENNReal.ofReal ((Real.sqrt R)⁻¹ * angularMajorant t) * 432 := by
  rw [← integrate_ray shape hR ht, ← lintegral_radialMajorant, ← lintegral_const_mul _ measurable_radialMajorant]
  exact lintegral_mono (ray_bound shape hR ht)

private theorem finite (shape : Shape) {R : ℝ} (hR : 0 < R) : integral shape R < ⊤ := by
  have hm := (integrable_angularMajorant.const_mul (Real.sqrt R)⁻¹).mul_const 432
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)]
      (fun t => (Real.sqrt R)⁻¹ * angularMajorant t * 432) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    change 0 ≤ (Real.sqrt R)⁻¹ * angularMajorant t * 432
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg R)) (angularMajorant_nonneg ht)) (by norm_num)
  have H := (hasFiniteIntegral_iff_ofReal hn).mp hm.hasFiniteIntegral
  rw [quadrature shape R hR, ENNReal.mul_lt_top_iff]
  refine Or.inl ⟨by norm_num, lt_of_le_of_lt (lintegral_mono_ae ?_) H⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg R)) (angularMajorant_nonneg ht))]
  norm_num only [ENNReal.ofReal_ofNat]
  exact angular_bound shape hR ht

end FourLogIntegrals

end OMA.S_mo_412199

theorem OMA.solution : type_of% @OMA.S_mo_412199.main := by
  intro shape R hR
  exact ⟨OMA.S_mo_412199.FourLogIntegrals.quadrature shape R hR,
    OMA.S_mo_412199.FourLogIntegrals.finite shape hR⟩
