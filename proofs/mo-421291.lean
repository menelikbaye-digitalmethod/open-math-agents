import OMAStatements.S_mo_421291

/-!
# Uniqueness of a stopped diffusion with survival-dependent noise

Source: https://mathoverflow.net/questions/421291
Credit: @laurilehtinen (bounded measurable drift, arbitrary independent positive starting law).
Iosif Pinelis previously treated the constant positive drift case. The first-passage
equation is classical. Here it is obtained from finite Brownian increments, and a
two-clock contraction handles the nonlinear feedback for every bounded measurable drift.
-/

noncomputable section

section
open Set Real

namespace SurvivalDiffusion

noncomputable def gaussianFactor (a b x : ℝ) : ℝ :=
  x ^ (-a) * Real.exp (-(b / x))

private theorem factor_deriv {a b x : ℝ} (hx : 0 < x) :
    HasDerivAt (gaussianFactor a b)
      (x ^ (-a - 1) * Real.exp (-(b / x)) * (b / x - a)) x := by
  have powD := Real.hasDerivAt_rpow_const (p := -a) (Or.inl hx.ne' : x ≠ 0 ∨ 1 ≤ -a)
  have expD := (((hasDerivAt_const x b).div (hasDerivAt_id x) hx.ne').neg).exp
  have power : x ^ (-a) = x ^ (-a - 1) * x := by
    simpa using Real.rpow_add_one hx.ne' (-a - 1)
  have raw : HasDerivAt (gaussianFactor a b)
      ((-a * x ^ (-a - 1)) * Real.exp (-(b / x)) +
        x ^ (-a) * (Real.exp (-(b / x)) * -((0 * x - b * 1) / x ^ 2))) x :=
    powD.mul expD
  have eqn : (-a * x ^ (-a - 1)) * Real.exp (-(b / x)) +
      x ^ (-a) * (Real.exp (-(b / x)) * -((0 * x - b * 1) / x ^ 2)) =
      x ^ (-a - 1) * Real.exp (-(b / x)) * (b / x - a) := by
    rw [power]
    field_simp [hx.ne']
    ring
  rwa [eqn] at raw

private theorem factor_bound {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    |x ^ (-a - 1) * Real.exp (-(b / x)) * (b / x - a)| ≤
      (a + 1) * x ^ (-a - 1) := by
  let z := b / x
  have hz : 0 ≤ z := div_nonneg hb hx.le
  have ep : 0 < Real.exp (-z) := Real.exp_pos _
  have small : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ze : z * Real.exp (-z) ≤ 1 := by
    have low := Real.add_one_le_exp z
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have ab : |z - a| ≤ z + a := by
    rw [abs_le]
    constructor <;> linarith
  have prod : Real.exp (-z) * |z - a| ≤ a + 1 := by
    calc
      _ ≤ Real.exp (-z) * (z + a) := mul_le_mul_of_nonneg_left ab ep.le
      _ ≤ _ := by nlinarith [mul_nonneg ha (sub_nonneg.mpr small)]
  change |x ^ (-a - 1) * Real.exp (-z) * (z - a)| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _), abs_of_pos ep]
  nlinarith [mul_nonneg (Real.rpow_nonneg hx.le (-a - 1)) (sub_nonneg.mpr prod)]

theorem gaussian_variance_comparison {a b l r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < l) (hlr : l ≤ r) :
    |gaussianFactor a b r - gaussianFactor a b l| ≤
      ((a + 1) * l ^ (-a - 1)) * (r - l) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun x : ℝ =>
    x ^ (-a - 1) * Real.exp (-(b / x)) * (b / x - a)) (a := l) (b := r)
    (fun x hx => (factor_deriv (hl.trans_le hx.1)).hasDerivWithinAt) _ r (right_mem_Icc.mpr hlr)
  intro x hx
  simpa only [Real.norm_eq_abs] using (factor_bound ha hb (hl.trans_le hx.1)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl hx.1 (by linarith)) (by linarith))

private theorem with_lower_bound {a b l v z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < l) (hv : l ≤ v) (hz : l ≤ z) :
    |gaussianFactor a b v - gaussianFactor a b z| ≤
      ((a + 1) * l ^ (-a - 1)) * |v - z| := by
  have oneSide {x y : ℝ} (hx : l ≤ x) (hxy : x ≤ y) :
      |gaussianFactor a b y - gaussianFactor a b x| ≤
        ((a + 1) * l ^ (-a - 1)) * (y - x) := by
    refine (gaussian_variance_comparison ha hb (hl.trans_le hx) hxy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hl hx (by linarith)) (by linarith)) (sub_nonneg.mpr hxy)
  rcases le_total z v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide hz h
  · rw [abs_sub_comm (gaussianFactor a b v), abs_sub_comm v, abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide hv h

private theorem factor_size {a b l v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) (hv : l ≤ v) :
    |gaussianFactor a b v| ≤ l ^ (-a) := by
  have pos := hl.trans_le hv
  rw [gaussianFactor, abs_mul, abs_of_nonneg (Real.rpow_nonneg pos.le _), abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ v ^ (-a) * 1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hb pos.le))) (Real.rpow_nonneg pos.le _)
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_nonpos hl hv (neg_nonpos.mpr ha)

noncomputable def kernelSlope (velocity displacement variance rate : ℝ) : ℝ :=
  velocity * gaussianFactor (1/2) (displacement^2/2) variance -
    (displacement/2) * (rate * gaussianFactor (3/2) (displacement^2/2) variance)

theorem kernel_slope_change {v z l q p d velocity : ℝ} (hl : 0 < l)
    (hv : l ≤ v) (hz : l ≤ z) (hq : |q| ≤ 1) :
    |kernelSlope velocity d v q - kernelSlope velocity d z p| ≤
      |velocity| * ((3/2) * l ^ (-(3 : ℝ)/2) * |v-z|) +
      |d/2| * ((5/2) * l ^ (-(5 : ℝ)/2) * |v-z| + |q-p| * l ^ (-(3 : ℝ)/2)) := by
  let G (a x : ℝ) := gaussianFactor a (d^2/2) x
  have hb : 0 ≤ d^2/2 := by positivity
  have A : |G (1/2) v - G (1/2) z| ≤ 3/2*l^(-(3 : ℝ)/2)*|v-z| := by
    have H := with_lower_bound (a := 1/2) (by norm_num) hb hl hv hz
    norm_num at H ⊢
    exact H
  have B : |G (3/2) v - G (3/2) z| ≤ 5/2*l^(-(5 : ℝ)/2)*|v-z| := by
    have H := with_lower_bound (a := 3/2) (by norm_num) hb hl hv hz
    norm_num at H ⊢
    exact H
  have C : |G (3/2) z| ≤ l^(-(3 : ℝ)/2) := by
    have H := factor_size (a := 3/2) (by norm_num) hb hl hz
    norm_num [G] at H ⊢
    exact H
  have rate : |q * G (3/2) v - p * G (3/2) z| ≤
      5/2*l^(-(5 : ℝ)/2)*|v-z| + |q - p| * l^(-(3 : ℝ)/2) := by
    rw [show q * G (3/2) v - p * G (3/2) z =
      q * (G (3/2) v - G (3/2) z) + (q-p) * G (3/2) z by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans (by simpa using B))
      (mul_le_mul_of_nonneg_left C (abs_nonneg _))
  change |velocity*G (1/2) v - (d/2)*(q*G (3/2) v) -
    (velocity*G (1/2) z - (d/2)*(p*G (3/2) z))| ≤ _
  rw [show velocity*G (1/2) v - (d/2)*(q*G (3/2) v) -
    (velocity*G (1/2) z - (d/2)*(p*G (3/2) z)) =
    velocity*(G (1/2) v-G (1/2) z) - (d/2)*(q*G (3/2) v-p*G (3/2) z) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left A (abs_nonneg _))
    (mul_le_mul_of_nonneg_left rate (abs_nonneg _))

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace SurvivalDiffusion

def normalCDF (s : ℝ) : ℝ := (gaussianReal 0 1).real (Iic s)

theorem normalCDF_deriv (s : ℝ) : HasDerivAt normalCDF (gaussianPDFReal 0 1 s) s := by
  let φ := gaussianPDFReal 0 1
  have cont : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  have ig : Integrable φ := integrable_gaussianPDFReal _ _
  have all (t : ℝ) : normalCDF t = (∫ x in (0:ℝ)..t, φ x) + ∫ x in Iic (0:ℝ), φ x := by
    have H := intervalIntegral.integral_Iic_sub_Iic (ig.integrableOn (s:=Iic 0)) (ig.integrableOn (s:=Iic t))
    rw [normalCDF,measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic (fun x _ => gaussianPDFReal_nonneg _ _ _))]
    dsimp [φ] at H ⊢
    linarith
  change HasDerivAt (fun t => normalCDF t) _ _
  simp_rw [all]
  exact (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 s)
    cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt).add_const _

theorem normalCDF_zero : normalCDF 0 = 1/2 := by
  let μ := gaussianReal 0 1
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have sym : μ.map (fun x : ℝ => -x) = μ := by simp [μ,gaussianReal_map_neg]
  have pre : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by ext; simp
  have swap : μ.real (Iic 0) = μ.real (Ici 0) := by
    calc
      _ = (μ.map (fun x : ℝ => -x)).real (Iic 0) := by rw [sym]
      _ = _ := by rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,pre]
  have e := measureReal_add_measureReal_compl (μ:=μ) (s:=Iic (0:ℝ)) measurableSet_Iic
  rw [compl_Iic,probReal_univ,measureReal_congr Ioi_ae_eq_Ici,←swap] at e
  change μ.real (Iic 0) = _
  linarith

theorem normal_tail_scaled (v : ℝ≥0) (hv : 0 < v) (d : ℝ) :
    (gaussianReal 0 v).real (Iic (-d)) = normalCDF (-d*(v:ℝ)^(-(1/2:ℝ))) := by
  have law : (gaussianReal 0 1).map ((v.sqrt : ℝ)*·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext (by change (v.sqrt : ℝ)^2 = v; exact_mod_cast NNReal.sq_sqrt v)
  have pos : 0 < (v.sqrt : ℝ) := by exact_mod_cast NNReal.sqrt_pos.mpr hv
  rw [←law,map_measureReal_apply (by fun_prop) measurableSet_Iic,normalCDF]
  apply congrArg ((gaussianReal 0 1).real)
  ext x
  change (v.sqrt : ℝ)*x ≤ -d ↔ x ≤ -d*(v:ℝ)^(-(1/2:ℝ))
  rw [Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow,←div_eq_mul_inv,←Real.coe_sqrt,le_div_iff₀ pos,mul_comm]

def normalConstant : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem gaussian_kernel_deriv {d v : ℝ → ℝ} {s b q : ℝ} (hd : HasDerivAt d (-b) s)
    (hv : HasDerivAt v (-q) s) (pos : 0 < v s) :
    HasDerivAt (fun t => normalCDF (-d t * (v t)^(-(1/2:ℝ))))
      (normalConstant*kernelSlope b (d s) (v s) q) s := by
  have powD := (Real.hasDerivAt_rpow_const (p:= -(1/2:ℝ)) (Or.inl pos.ne' : v s ≠ 0 ∨ 1 ≤ -(1/2:ℝ))).comp s hv
  have inner := hd.neg.mul powD
  have full := (normalCDF_deriv _).comp s inner
  have sq : ((v s)^(-(1/2:ℝ)))^2 = (v s)⁻¹ := by
    rw [←Real.rpow_mul_natCast pos.le,show -(1/2:ℝ)*(2:ℕ) = -1 by norm_num,Real.rpow_neg_one]
  have exponent : -(-d s*(v s)^(-(1/2:ℝ)))^2/2 = -(d s^2/2/v s) := by rw [mul_pow,sq]; ring
  apply full.congr_deriv
  unfold normalConstant kernelSlope gaussianFactor gaussianPDFReal
  simp only [Pi.mul_apply,Pi.neg_apply,Function.comp_apply,NNReal.coe_one,mul_one,sub_zero,exponent]
  rw [show -(1/2:ℝ)-1 = -(3/2:ℝ) by norm_num]
  ring

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology Interval NNReal

namespace SurvivalDiffusion

/-- The first-passage Gaussian kernel has an absolutely continuous restriction
whenever the drift and variance are Lipschitz and the variance stays positive. -/
theorem gaussian_kernel_ac {d v : ℝ → ℝ} {a b L H M : ℝ} {Kd Kv : ℝ≥0}
    (ld : LipschitzOnWith Kd d (uIcc a b)) (lv : LipschitzOnWith Kv v (uIcc a b))
    (hL : 0 < L) (range : ∀ t ∈ uIcc a b, d t ∈ Icc (-M) M ∧ v t ∈ Icc L H) :
    AbsolutelyContinuousOnInterval (fun s => normalCDF (-d s*(v s)^(-(1/2:ℝ)))) a b := by
  let box := (Icc (-M) M) ×ˢ (Icc L H)
  let F (z : ℝ × ℝ) := normalCDF (-z.1*z.2^(-(1/2:ℝ)))
  have smooth : ContDiff ℝ 1 normalCDF := by
    apply contDiff_one_iff_deriv.mpr
    constructor
    · exact fun t => (normalCDF_deriv _).differentiableAt
    · have eq : deriv normalCDF = gaussianPDFReal 0 1 := funext fun _ => (normalCDF_deriv _).deriv
      rw [eq]
      unfold gaussianPDFReal
      fun_prop
  have powF : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => z.2^(-(1/2:ℝ))) box :=
    contDiff_snd.contDiffOn.rpow_const_of_ne fun z hz => (hL.trans_le hz.2.1).ne'
  have smoothF : ContDiffOn ℝ 1 F box :=
    smooth.comp_contDiffOn (contDiff_fst.contDiffOn.neg.mul powF)
  obtain ⟨K,hK⟩ := smoothF.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  exact (hK.comp (ld.prodMk lv) range).absolutelyContinuousOnInterval

/-- The ratio of the remaining drift to the noise standard deviation vanishes
as the two times meet, even when both clocks have only measurable rates. -/
theorem gaussian_kernel_terminal {d v : ℝ → ℝ} {a T B : ℝ} (ha : a < T) (hB : 0 ≤ B)
    (bounds : ∀ s ∈ Ioo a T, |d s| ≤ B*(T-s) ∧ (T-s)/4 ≤ v s) :
    Tendsto (fun s => normalCDF (-d s*(v s)^(-(1/2:ℝ)))) (𝓝[<] T) (𝓝 (1/2)) := by
  have t0 : Tendsto (fun s : ℝ => T-s) (𝓝[<] T) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=T)).sub (show Tendsto id (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds)
  have lim : Tendsto (fun s : ℝ => 2*B*Real.sqrt (T-s)) (𝓝[<] T) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=2*B)).mul (Real.continuous_sqrt.continuousAt.tendsto.comp t0)
  have estimate : ∀ᶠ s in 𝓝[<] T, |-d s*(v s)^(-(1/2:ℝ))| ≤ 2*B*Real.sqrt (T-s) := by
    filter_upwards [Ioo_mem_nhdsLT ha] with s hs
    have hu := sub_pos.mpr hs.2
    have h := bounds s hs
    have hv : 0 < v s := by linarith [h.2]
    have root : Real.sqrt (T-s) ≤ 2*Real.sqrt (v s) := by
      nlinarith [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le,Real.sqrt_nonneg (T-s),Real.sqrt_nonneg (v s),h.2]
    rw [Real.rpow_neg hv.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv,abs_div,abs_neg,
      abs_of_pos (Real.sqrt_pos.mpr hv),div_le_iff₀ (Real.sqrt_pos.mpr hv)]
    calc
      |d s| ≤ B*(T-s) := h.1
      _ = B*Real.sqrt (T-s)*Real.sqrt (T-s) := by rw [mul_assoc,Real.mul_self_sqrt hu.le]
      _ ≤ B*Real.sqrt (T-s)*(2*Real.sqrt (v s)) :=
        mul_le_mul_of_nonneg_left root (mul_nonneg hB (Real.sqrt_nonneg _))
      _ = _ := by ring
  have zero : Tendsto (fun s => -d s*(v s)^(-(1/2:ℝ))) (𝓝[<] T) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) estimate lim)
  simpa only [Function.comp_def, normalCDF_zero] using (normalCDF_deriv 0).continuousAt.tendsto.comp zero

/-- Pass the fundamental theorem of calculus from compact subintervals to a
one-sided endpoint, for an integrable derivative and a specified finite limit. -/
theorem endpoint_primitive {K k : ℝ → ℝ} {s T c : ℝ} (hs : s < T)
    (ig : IntervalIntegrable k volume s T) (limit : Tendsto K (𝓝[<] T) (𝓝 c))
    (ac : ∀ u ∈ Ioo s T, AbsolutelyContinuousOnInterval K s u)
    (dk : ∀ᵐ x, x ∈ Ioo s T → HasDerivAt K (k x) x) :
    K s = c-∫ x in s..T, k x := by
  have eq : ∀ᶠ u in 𝓝[<] T, (∫ x in s..u, k x) = K u-K s := by
    filter_upwards [Ioo_mem_nhdsLT hs] with u hu
    rw [←(ac u hu).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [dk] with x hx hxu
    rw [uIoc_of_le hu.1.le] at hxu
    exact (hx ⟨hxu.1,hxu.2.trans_lt hu.2⟩).deriv.symm
  have limI : Tendsto (fun u => ∫ x in s..u, k x) (𝓝[<] T) (𝓝 (∫ x in s..T, k x)) := by
    rw [←nhdsWithin_Ioo_eq_nhdsLT hs]
    exact ((intervalIntegral.continuousOn_primitive_interval' ig left_mem_uIcc) T right_mem_uIcc).mono
      (by rw [uIcc_of_le hs.le]; exact Ioo_subset_Icc_self)
  have result := tendsto_nhds_unique limI ((limit.sub_const (K s)).congr' (eq.mono fun _ h => h.symm))
  linarith

end SurvivalDiffusion
end

section
open Real Set

namespace SurvivalDiffusion

private theorem scale_half {u : ℝ} (hu : 0 < u) :
    (u/4)^(-(1/2:ℝ)) = 2*u^(-(1/2:ℝ)) := by
  rw [Real.rpow_neg (by positivity),Real.rpow_neg hu.le,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,
    Real.sqrt_div hu.le,show Real.sqrt 4 = 2 by norm_num]
  ring

private theorem cancel_power {u p : ℝ} (hu : 0 < u) : u*u^(p-1) = u^p := by
  rw [Real.rpow_sub_one hu.ne']; field_simp

private theorem scale_three {u : ℝ} (hu : 0 < u) :
    (u/4)^(-(3:ℝ)/2) = 8*u^(-(3:ℝ)/2) := by
  rw [show -(3:ℝ)/2 = -(1/2:ℝ)-1 by norm_num,Real.rpow_sub_one (by positivity : u/4 ≠ 0),
    Real.rpow_sub_one hu.ne',scale_half hu]
  ring

private theorem scale_five {u : ℝ} (hu : 0 < u) :
    (u/4)^(-(5:ℝ)/2) = 32*u^(-(5:ℝ)/2) := by
  rw [show -(5:ℝ)/2 = -(3:ℝ)/2-1 by norm_num,Real.rpow_sub_one (by positivity : u/4 ≠ 0),
    Real.rpow_sub_one hu.ne',scale_three hu]
  ring

private theorem gaussian_factor_le {a d v l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hv : l ≤ v) :
    |gaussianFactor a (d^2/2) v| ≤ l^(-a) := by
  have pos := hl.trans_le hv
  rw [gaussianFactor,abs_mul,abs_of_nonneg (Real.rpow_nonneg pos.le _),abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ v^(-a)*1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (by positivity)
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_nonpos hl hv (neg_nonpos.mpr ha)

/-- For a drift bounded by B and a variance rate between one quarter and one,
the hitting kernel derivative is at most 6B times the inverse square root. -/
theorem slope_size {b d v q u B : ℝ} (hu : 0 < u) (hb : |b| ≤ B) (hd : |d| ≤ B*u)
    (hv : u/4 ≤ v) (hq : |q| ≤ 1) :
    |kernelSlope b d v q| ≤ 6*B*u^(-(1/2:ℝ)) := by
  have first := gaussian_factor_le (a:=1/2) (d:=d) (by norm_num) (by positivity : 0<u/4) hv
  have third := gaussian_factor_le (a:=3/2) (d:=d) (by norm_num) (by positivity : 0<u/4) hv
  rw [scale_half hu] at first
  rw [show -(3/2:ℝ) = -(3:ℝ)/2 by ring,scale_three hu] at third
  have cancel : u*u^(-(3:ℝ)/2) = u^(-(1/2:ℝ)) := by
    convert cancel_power (p:= -(1/2:ℝ)) hu using 2 <;> norm_num
  have last : |q*gaussianFactor (3/2) (d^2/2) v| ≤ 8*u^(-(3:ℝ)/2) := by
    rw [abs_mul]
    simpa using mul_le_mul hq third (abs_nonneg _) zero_le_one
  unfold kernelSlope
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have sum := add_le_add (mul_le_mul hb first (abs_nonneg _) ((abs_nonneg b).trans hb))
    (mul_le_mul (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ)≤2)) last (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans hd) (by norm_num)))
  apply sum.trans
  rw [←cancel]
  ring_nf
  exact le_rfl

/-- Two kernels with the same drift have an integrable common estimate when
their integrated variances and pointwise rates differ. -/
theorem slope_diff {b d v z q p u B : ℝ} (hu : 0 < u) (hb : |b| ≤ B) (hd : |d| ≤ B*u)
    (hv : u/4 ≤ v) (hz : u/4 ≤ z) (hq : |q| ≤ 1) :
    |kernelSlope b d v q - kernelSlope b d z p| ≤
      52*B*u^(-(3:ℝ)/2)*|v-z| + 4*B*u^(-(1/2:ℝ))*|q-p| := by
  have raw := kernel_slope_change (velocity:=b) (d:=d) (p:=p) (by positivity : 0<u/4) hv hz hq
  rw [scale_three hu,scale_five hu,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at raw
  apply raw.trans
  have c1 : u*u^(-(3:ℝ)/2) = u^(-(1/2:ℝ)) := by convert cancel_power (p:= -(1/2:ℝ)) hu using 2 <;> norm_num
  have c2 : u*u^(-(5:ℝ)/2) = u^(-(3:ℝ)/2) := by convert cancel_power (p:= -(3:ℝ)/2) hu using 2 <;> norm_num
  refine (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ)≤2)) (by positivity))).trans ?_
  apply le_of_eq
  calc
    _ = 12*B*u^(-(3:ℝ)/2)*|v-z| + 40*B*(u*u^(-(5:ℝ)/2))*|v-z| +
        4*B*(u*u^(-(3:ℝ)/2))*|q-p| := by ring
    _ = _ := by rw [c2,c1] <;> ring

end SurvivalDiffusion
end

section
open MeasureTheory Set
open scoped Interval

namespace SurvivalDiffusion

noncomputable def noise (drift survival : ℝ) : ℝ :=
  if 0 < drift then (1 + survival)⁻¹ else 1

private theorem amp_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ (1 + x)⁻¹ ∧ (1 + x)⁻¹ ≤ 1 := by
  have pos : 0 < 1 + x := by linarith [hx.1]
  rw [← one_div, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith [hx.1, hx.2]

theorem variance_range {b x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (noise b x) ^ 2 ∈ Icc (1 / 4 : ℝ) 1 := by
  rcases amp_bounds hx with ⟨hl, hu⟩
  unfold noise
  split_ifs
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ (1+x)⁻¹ + 1/2 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + (1+x)⁻¹ by linarith)]
  · norm_num

theorem variance_change {b x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |(noise b x) ^ 2 - (noise b y) ^ 2| ≤ 2 * |x - y| := by
  unfold noise
  by_cases hb : 0 < b
  · simp only [if_pos hb]
    have px : 0 < 1 + x := by linarith [hx.1]
    have py : 0 < 1 + y := by linarith [hy.1]
    have diff : (1 + x)⁻¹ - (1 + y)⁻¹ = (y - x) / ((1 + x) * (1 + y)) := by
      field_simp
      ring
    have d : |(1 + x)⁻¹ - (1 + y)⁻¹| ≤ |x - y| := by
      rw [diff, abs_div, abs_of_pos (mul_pos px py), abs_sub_comm y x,
        div_le_iff₀ (mul_pos px py)]
      have prod : 1 ≤ (1 + x) * (1 + y) := by nlinarith [mul_nonneg hx.1 hy.1, hx.1, hy.1]
      nlinarith [mul_nonneg (abs_nonneg (x-y)) (sub_nonneg.mpr prod)]
    have bx := amp_bounds hx
    have by' := amp_bounds hy
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith [bx.1, by'.1] : 0 ≤ (1+x)⁻¹ + (1+y)⁻¹)]
    nlinarith [mul_nonneg (abs_nonneg ((1+x)⁻¹ - (1+y)⁻¹))
      (show 0 ≤ 2 - ((1+x)⁻¹ + (1+y)⁻¹) by linarith [bx.2, by'.2])]
  · simp [hb, abs_nonneg]

theorem integrated_change {b f g : ℝ → ℝ} {a t e : ℝ} (hat : a ≤ t)
    (hf : IntervalIntegrable (fun s => noise (b s) (f s) ^ 2) volume a t)
    (hg : IntervalIntegrable (fun s => noise (b s) (g s) ^ 2) volume a t)
    (bounds : ∀ s ∈ Icc a t, f s ∈ Icc (0 : ℝ) 1 ∧ g s ∈ Icc (0 : ℝ) 1 ∧ |f s-g s| ≤ e) :
    |(∫ s in a..t, noise (b s) (f s)^2) - (∫ s in a..t, noise (b s) (g s)^2)| ≤
      2 * e * (t-a) := by
  rw [← intervalIntegral.integral_sub hf hg]
  have bd (s : ℝ) (hs : s ∈ Set.uIoc a t) :
      ‖noise (b s) (f s)^2-noise (b s) (g s)^2‖ ≤ 2*e := by
    rw [Set.uIoc_of_le hat] at hs
    have h := bounds s ⟨hs.1.le, hs.2⟩
    exact (variance_change (b := b s) h.1 h.2.1).trans (by linarith [h.2.2])
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hat)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const bd)

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Real Filter intervalIntegral
open scoped NNReal Interval Topology

namespace SurvivalDiffusion

def primitive (rate : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, rate s

/-- Bounded measurable rates have globally Lipschitz primitives, whose
almost-everywhere derivatives are the original rates. -/
theorem bounded_integrable {g : ℝ → ℝ} (mg : Measurable g) {B : ℝ} (bd : ∀ s, |g s| ≤ B)
    (a t : ℝ) : IntervalIntegrable g volume a t := by
  apply intervalIntegrable_iff.mpr
  exact (intervalIntegrable_const (μ:=volume) (a:=a) (b:=t) (c:=B)).def'.mono' mg.aestronglyMeasurable (ae_of_all _ (fun s => bd s))

theorem primitive_sub {g : ℝ → ℝ} {a t : ℝ} (ia : IntervalIntegrable g volume 0 a)
    (it : IntervalIntegrable g volume a t) : primitive g t-primitive g a = ∫ s in a..t, g s := by
  unfold primitive
  rw [←intervalIntegral.integral_add_adjacent_intervals ia it]
  ring

theorem primitive_lip {g : ℝ → ℝ} (mg : Measurable g) {B : ℝ≥0} (bd : ∀ s, |g s| ≤ B) :
    LipschitzWith B (primitive g) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro t a
  rw [Real.dist_eq,Real.dist_eq,primitive_sub (bounded_integrable mg bd 0 a) (bounded_integrable mg bd a t)]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (f:=g) (a:=a) (b:=t) (C:=B) (fun s _ => bd s)

theorem primitive_rate_range {q : ℝ → ℝ} (mq : Measurable q) (rng : ∀ s, q s ∈ Icc (1/4:ℝ) 1)
    {s t : ℝ} (hst : s ≤ t) :
    (t-s)/4 ≤ primitive q t - primitive q s ∧ primitive q t - primitive q s ≤ t-s := by
  have bound (u : ℝ) : |q u| ≤ 1 := by rw [abs_of_nonneg (by linarith [(rng u).1])]; exact (rng u).2
  have ig := bounded_integrable mq bound
  rw [primitive_sub (ig 0 s) (ig s t)]
  have lo := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c:=(1/4:ℝ))) (ig s t) (fun u _ => (rng u).1)
  have hi := intervalIntegral.integral_mono_on hst (ig s t) (intervalIntegrable_const (c:=(1:ℝ))) (fun u _ => (rng u).2)
  simpa [intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv] using And.intro lo hi

theorem primitive_deriv {g : ℝ → ℝ} (mg : Measurable g) {B : ℝ} (bd : ∀ s, |g s| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt (primitive g) (g s) s := by
  have res := (bounded_integrable mg bd 0 T).ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at res
  filter_upwards [res] with s h hs
  exact h hs 0 (left_mem_Icc.mpr hT)

def clockKernel (b q : ℝ → ℝ) (t s : ℝ) :=
  normalCDF (-(primitive b t-primitive b s)*(primitive q t-primitive q s)^(-(1/2:ℝ)))

def clockSlope (b q : ℝ → ℝ) (t s : ℝ) :=
  normalConstant * kernelSlope (b s) (primitive b t-primitive b s) (primitive q t-primitive q s) (q s)

private lemma lipschitz_difference {g : ℝ → ℝ} {C : ℝ≥0} (h : LipschitzWith C g) (t : ℝ) :
    LipschitzWith C (fun s => g t - g s) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro a b
  simp only [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm (g b)]
  exact h.dist_le_mul a b

theorem clock_primitive {b q : ℝ → ℝ} (mb : Measurable b) (mq : Measurable q) {B : ℝ≥0}
    (bd : ∀ s, |b s| ≤ B) (rng : ∀ s, q s ∈ Icc (1/4:ℝ) 1) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (clockSlope b q T) volume 0 T ∧
    ∀ s ∈ Ioo 0 T, clockKernel b q T s = 1/2-∫ u in s..T, clockSlope b q T u := by
  let d := fun s => primitive b T-primitive b s
  let v := fun s => primitive q T-primitive q s
  have qb (u : ℝ) : |q u| ≤ (1:ℝ≥0) := by rw [abs_of_nonneg (by linarith [(rng u).1])]; exact (rng u).2
  have ld := lipschitz_difference (primitive_lip mb bd) T
  have lv := lipschitz_difference (primitive_lip mq qb) T
  have drift (s : ℝ) (h : s ≤ T) : |d s| ≤ B*(T-s) := by
    simpa [d,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)] using (primitive_lip mb bd).dist_le_mul T s
  have variance {s : ℝ} (h : s ≤ T) : (T-s)/4 ≤ v s ∧ v s ≤ T-s := primitive_rate_range mq rng h
  have hC : 0 ≤ normalConstant := by unfold normalConstant; positivity
  have md : Measurable d := ld.continuous.measurable
  have mv : Measurable v := lv.continuous.measurable
  have mSlope : Measurable (clockSlope b q T) := by
    change Measurable (fun s => normalConstant*kernelSlope (b s) (d s) (v s) (q s))
    unfold kernelSlope gaussianFactor
    fun_prop
  have major : IntervalIntegrable (fun s : ℝ => normalConstant*(6*B)*(T-s)^(-(1/2:ℝ))) volume 0 T := by
    have powI : IntervalIntegrable (fun x : ℝ => x^(-(1/2:ℝ))) volume 0 T :=
      intervalIntegrable_rpow' (by norm_num)
    simpa using (powI.comp_sub_left T).symm.const_mul (normalConstant*(6*B))
  have ig : IntervalIntegrable (clockSlope b q T) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le] at major ⊢
    apply major.mono' mSlope.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change |normalConstant*kernelSlope (b s) (d s) (v s) (q s)| ≤ _
    rw [abs_mul,abs_of_nonneg hC]
    have bound := slope_size (sub_pos.mpr hs.2) (bd s) (drift s hs.2.le) (variance hs.2.le).1 (qb s)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bound hC
  refine ⟨ig,?_⟩
  intro s hs
  apply endpoint_primitive hs.2
  · exact ig.mono_set (by rw [uIcc_of_le hT.le,uIcc_of_le hs.2.le]; exact Icc_subset_Icc_left hs.1.le)
  · exact gaussian_kernel_terminal hs.2 B.coe_nonneg (fun z hz => ⟨drift z hz.2.le,(variance hz.2.le).1⟩)
  · intro u hu
    apply gaussian_kernel_ac ld.lipschitzOnWith lv.lipschitzOnWith (L:=(T-u)/4) (H:=T) (M:=B*T) (by linarith [hu.2])
    intro z hz
    rw [uIcc_of_le hu.1.le] at hz
    have zT := hz.2.trans hu.2.le
    have nz := hs.1.le.trans hz.1
    have D := abs_le.mp ((drift z zT).trans (mul_le_mul_of_nonneg_left (by linarith : T-z ≤ T) B.coe_nonneg))
    exact ⟨D,by constructor <;> linarith [(variance zT).1,(variance zT).2,hz.2]⟩
  · filter_upwards [primitive_deriv mb bd hT.le,primitive_deriv mq qb hT.le] with z dz vz hz
    have sub : z ∈ Icc 0 T := ⟨(hs.1.trans hz.1).le,hz.2.le⟩
    exact gaussian_kernel_deriv (by simpa using (dz sub).const_sub (primitive b T))
      (by simpa using (vz sub).const_sub (primitive q T)) (by linarith [(variance hz.2.le).1,hz.2] : 0 < v z)

end SurvivalDiffusion
end

section
namespace SurvivalDiffusion

def AgreeUntil (f g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ a → f t = g t

theorem agree_of_contraction {error factor : ℝ} (he : 0 ≤ error) (hf : factor < 1)
    (bound : error ≤ factor * error) : error = 0 := by
  by_contra h
  have hp : 0 < error := lt_of_le_of_ne he (Ne.symm h)
  nlinarith [mul_pos (sub_pos.mpr hf) hp]

theorem agree_all {f g : ℝ → ℝ} {a : ℝ} (initial : AgreeUntil f g a)
    (advance : ∀ T, a < T → ∃ h : ℝ, 0 < h ∧ ∀ s, a ≤ s → s < T →
      AgreeUntil f g s → AgreeUntil f g (min T (s + h))) :
    ∀ t, 0 ≤ t → f t = g t := by
  intro t ht
  by_cases early : t ≤ a
  · exact initial t ht early
  obtain ⟨h, hh, step⟩ := advance t (lt_of_not_ge early)
  have grid (n : ℕ) : AgreeUntil f g (min t (a + n * h)) := by
    induction n with
    | zero => simpa [min_eq_right (le_of_not_ge early)] using initial
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      by_cases endpt : a + (n : ℝ) * h < t
      · rw [min_eq_right endpt.le] at ih
        exact step _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hh.le)) endpt ih
      · have past : t ≤ a + (n : ℝ) * h := le_of_not_gt endpt
        rw [min_eq_left past] at ih
        rwa [min_eq_left (show t ≤ a + (n : ℝ) * h + h by linarith)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / h)
  have reaches : t ≤ a + (n : ℝ) * h := by
    have := (div_lt_iff₀ hh).mp hn
    linarith
  have result := grid n
  rw [min_eq_left reaches] at result
  exact result t ht le_rfl

end SurvivalDiffusion
end

section
open MeasureTheory Set Real
open scoped NNReal Interval

namespace SurvivalDiffusion

def rate (b F : ℝ → ℝ) (s : ℝ) := noise (b s) (1-F s)^2

theorem rate_meas {b F : ℝ → ℝ} (mb : Measurable b) (mF : Measurable F) : Measurable (rate b F) := by
  unfold rate noise
  apply Measurable.pow_const
  exact Measurable.ite (measurableSet_lt measurable_const mb) (by fun_prop) measurable_const

theorem rate_range {b F : ℝ → ℝ} (hF : ∀ s, F s ∈ Icc (0:ℝ) 1) (s : ℝ) :
    rate b F s ∈ Icc (1/4:ℝ) 1 := variance_range (by constructor <;> linarith [(hF s).1,(hF s).2])

theorem rate_bound {b F : ℝ → ℝ} (hF : ∀ s, F s ∈ Icc (0:ℝ) 1) (s : ℝ) : |rate b F s| ≤ 1 := by
  have H := rate_range (b:=b) hF s
  rw [abs_of_nonneg (by linarith [H.1])]
  exact H.2

theorem rate_change {b F G : ℝ → ℝ} (hf : ∀ s, F s ∈ Icc (0:ℝ) 1) (hg : ∀ s, G s ∈ Icc (0:ℝ) 1)
    (s : ℝ) : |rate b F s-rate b G s| ≤ 2*|F s-G s| := by
  have a : 1-F s ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [(hf s).1,(hf s).2]
  have z : 1-G s ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [(hg s).1,(hg s).2]
  simpa [rate,abs_sub_comm (G s)] using variance_change (b:=b s) a z

/-- After two candidate laws agree through a, only the part of (s,t) after
a contributes to the difference between their Brownian variance increments. -/
theorem variance_window {b F G : ℝ → ℝ} (mb : Measurable b) (mF : Measurable F) (mG : Measurable G)
    (hf : ∀ s, F s ∈ Icc (0:ℝ) 1) (hg : ∀ s, G s ∈ Icc (0:ℝ) 1)
    {a h t e : ℝ} (hat : a ≤ t) (hth : t ≤ a+h) (he : 0 ≤ e)
    (agree : AgreeUntil F G a) (err : ∀ u ∈ Icc a t, |F u-G u| ≤ e)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    |(primitive (rate b F) t-primitive (rate b F) s) -
      (primitive (rate b G) t-primitive (rate b G) s)| ≤ 2*e*min (t-s) h := by
  let z := max s a
  have toT : z ≤ t := max_le hs.2 hat
  have IF := bounded_integrable (rate_meas mb mF) (rate_bound (b:=b) hf)
  have IG := bounded_integrable (rate_meas mb mG) (rate_bound (b:=b) hg)
  have before : (∫ u in s..z, rate b F u) = ∫ u in s..z, rate b G u := by
    by_cases small : s ≤ a
    · have eq : z = a := max_eq_right small
      rw [eq]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le small] at hu
      simp only [rate,agree u (hs.1.trans hu.1) hu.2]
    · simp [z,max_eq_left (le_of_not_ge small)]
  have compare : |(∫ u in z..t, rate b F u)-(∫ u in z..t, rate b G u)| ≤ 2*e*(t-z) := by
    rw [←intervalIntegral.integral_sub (IF z t) (IG z t)]
    have bound (u : ℝ) (hu : u ∈ uIoc z t) : ‖rate b F u-rate b G u‖ ≤ 2*e := by
      rw [uIoc_of_le toT] at hu
      exact (rate_change hf hg u).trans (mul_le_mul_of_nonneg_left (err _ ⟨(le_max_right s a).trans hu.1.le,hu.2⟩) (by norm_num))
    simpa [abs_of_nonneg (sub_nonneg.mpr toT)] using intervalIntegral.norm_integral_le_of_norm_le_const bound
  rw [primitive_sub (IF 0 s) (IF s t),primitive_sub (IG 0 s) (IG s t),
    ←intervalIntegral.integral_add_adjacent_intervals (IF s z) (IF z t),
    ←intervalIntegral.integral_add_adjacent_intervals (IG s z) (IG z t),before,add_sub_add_left_eq_sub]
  apply compare.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_min (sub_le_sub_left (le_max_left s a) _) (by dsimp [z]; linarith [le_max_right s a])
end SurvivalDiffusion
end

section
open MeasureTheory Set intervalIntegral
open scoped Interval

namespace SurvivalDiffusion

private noncomputable def weight (h x : ℝ) : ℝ := min x h * x ^ (-(3 : ℝ) / 2)

private lemma below {x h : ℝ} (hx : 0 ≤ x) (hh : x ≤ h) :
    weight h x = x ^ (-(1 : ℝ) / 2) := by
  rw [weight, min_eq_left hh, mul_comm, ← Real.rpow_add_one' hx (by norm_num : -(3 : ℝ) / 2 + 1 ≠ 0)]
  norm_num

private lemma first_piece {a h : ℝ} (ha : 0 ≤ a) (hh : a ≤ h) :
    (∫ x in (0 : ℝ)..a, weight h x) = 2 * Real.sqrt a := by
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (by
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    exact below hx.1 (hx.2.trans hh))]
  rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
  norm_num
  ring

theorem singular_integral {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    (∫ x in (0 : ℝ)..t, min x h * x ^ (-(3 : ℝ) / 2)) ≤ 4 * Real.sqrt h := by
  change (∫ x in (0 : ℝ)..t, weight h x) ≤ _
  by_cases small : t ≤ h
  · rw [first_piece ht small]
    nlinarith [Real.sqrt_le_sqrt small, Real.sqrt_nonneg h]
  have hht : h ≤ t := (lt_of_not_ge small).le
  have away : (0 : ℝ) ∉ Set.uIcc h t := by
    rw [Set.uIcc_of_le hht]
    exact fun hx => (not_le_of_gt hh) hx.1
  have leftInt : IntervalIntegrable (weight h) volume 0 h := by
    refine (intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -1 / 2)).congr_uIoo ?_
    intro x hx
    rw [Set.uIoo_of_lt hh] at hx
    exact (below hx.1.le hx.2.le).symm
  have rightEq : Set.EqOn (weight h) (fun x : ℝ => h * x ^ (-(3 : ℝ) / 2)) (Set.uIcc h t) := by
    intro x hx
    rw [Set.uIcc_of_le hht] at hx
    exact congrArg (· * x ^ (-(3 : ℝ) / 2)) (min_eq_right hx.1)
  have rightInt : IntervalIntegrable (weight h) volume h t := by
    refine ((intervalIntegrable_rpow (r := -(3 : ℝ) / 2) (Or.inr away)).const_mul h).congr_uIoo ?_
    exact rightEq.symm.mono Set.uIoo_subset_uIcc_self
  rw [← intervalIntegral.integral_add_adjacent_intervals leftInt rightInt,
    first_piece hh.le le_rfl, intervalIntegral.integral_congr rightEq,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by norm_num, away⟩)]
  norm_num
  have invroot : h ^ (-(1 : ℝ) / 2) = (Real.sqrt h)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
  have cancel : h * (Real.sqrt h)⁻¹ = Real.sqrt h := by
    field_simp [Real.sqrt_ne_zero'.mpr hh]
    nlinarith [Real.sq_sqrt hh.le]
  have nonneg := Real.rpow_nonneg ht (-(1 : ℝ) / 2)
  nlinarith [mul_nonneg hh.le nonneg]

end SurvivalDiffusion
end

section
open MeasureTheory Set Real intervalIntegral
open scoped NNReal Interval

namespace SurvivalDiffusion

def cutWeight (h t s : ℝ) := min (t-s) h * (t-s)^(-(3:ℝ)/2)
def lateWeight (a t : ℝ) := (Ioi a).indicator (fun s : ℝ => (t-s)^(-(1/2:ℝ)))
def integrand (b F : ℝ → ℝ) (t s : ℝ) := F s * clockSlope b (rate b F) t s

/-- The two-clock kernel can be compared after an arbitrary previous
coincidence time. The larger singularity is multiplied by the clock window. -/
theorem pointwise_difference {b F G : ℝ → ℝ} (mb : Measurable b) (mF : Measurable F) (mG : Measurable G)
    {B : ℝ≥0} (bd : ∀ s, |b s| ≤ B) (hf : ∀ s, F s ∈ Icc (0:ℝ) 1) (hg : ∀ s, G s ∈ Icc (0:ℝ) 1)
    {a h t e : ℝ} (hat : a ≤ t) (hth : t ≤ a+h) (he : 0 ≤ e)
    (agree : AgreeUntil F G a) (err : ∀ u ∈ Icc a t, |F u-G u| ≤ e) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    |integrand b F t s-integrand b G t s| ≤
      normalConstant*(B*e)*(104*cutWeight h t s+14*lateWeight a t s) := by
  let u := t-s
  let d := primitive b t-primitive b s
  let v := primitive (rate b F) t - primitive (rate b F) s
  let z := primitive (rate b G) t - primitive (rate b G) s
  let q := rate b F s
  let p := rate b G s
  let n : ℝ := if a < s then 1 else 0
  let W := u^(-(1/2:ℝ))
  let J := u^(-(3:ℝ)/2)
  have hu : 0 < u := sub_pos.mpr hs.2
  have hw : 0 ≤ W := Real.rpow_nonneg hu.le _
  have hj : 0 ≤ J := Real.rpow_nonneg hu.le _
  have bn := B.coe_nonneg
  have cpos : 0 ≤ normalConstant := by unfold normalConstant; positivity
  have dd : |d| ≤ B*u := by
    simpa [d,u,Real.dist_eq,abs_of_nonneg hu.le] using (primitive_lip mb bd).dist_le_mul t s
  have vmin : u/4 ≤ v := (primitive_rate_range (rate_meas mb mF) (rate_range hf) hs.2.le).1
  have zmin : u/4 ≤ z := (primitive_rate_range (rate_meas mb mG) (rate_range hg) hs.2.le).1
  have vd : |v-z| ≤ 2*e*min u h := variance_window mb mF mG hf hg hat hth he agree err ⟨hs.1.le,hs.2.le⟩
  have fd : |F s-G s| ≤ e*n := by
    by_cases h : a < s
    · simpa [n,h] using err s ⟨h.le,hs.2.le⟩
    · simp [n,h,agree s hs.1.le (le_of_not_gt h)]
  have qd : |q-p| ≤ 2*e*n := by
    exact (rate_change hf hg s).trans (by linarith [mul_le_mul_of_nonneg_left fd (by norm_num : (0:ℝ)≤2)])
  have gs : |G s| ≤ 1 := by rw [abs_of_nonneg (hg s).1]; exact (hg s).2
  let k := kernelSlope (b s) d v q
  let j := kernelSlope (b s) d z p
  have size : |k| ≤ 6*B*W := slope_size hu (bd s) dd vmin (rate_bound hf s)
  have delta : |k-j| ≤ 52*B*J*(2*e*min u h)+4*B*W*(2*e*n) := by
    exact (slope_diff hu (bd s) dd vmin zmin (rate_bound hf s)).trans
      (add_le_add (mul_le_mul_of_nonneg_left vd (by positivity)) (mul_le_mul_of_nonneg_left qd (by positivity)))
  have weak : lateWeight a t s = n*W := by
    by_cases h : a < s <;> simp [lateWeight,n,W,u,h,Set.indicator]
  change |F s*(normalConstant*k)-G s*(normalConstant*j)| ≤ _
  rw [show F s*(normalConstant*k)-G s*(normalConstant*j) = normalConstant*((F s-G s)*k+G s*(k-j)) by ring,
    abs_mul,abs_of_nonneg cpos,weak]
  have estimate : |(F s-G s)*k+G s*(k-j)| ≤ (e*n)*(6*B*W)+(52*B*J*(2*e*min u h)+4*B*W*(2*e*n)) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul fd size (abs_nonneg _) ((abs_nonneg _).trans fd))
      ((mul_le_mul_of_nonneg_right gs (abs_nonneg _)).trans (by simpa using delta))
  apply (mul_le_mul_of_nonneg_left estimate cpos).trans
  apply le_of_eq
  change _ = normalConstant*(B*e)*(104*(min u h*J)+14*(n*W))
  ring

theorem late_integral {a t h : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hth : t ≤ a+h) :
    (∫ s in (0:ℝ)..t, lateWeight a t s) ≤ 2*Real.sqrt h := by
  have sets : Ioc (0:ℝ) t ∩ Ioi a = Ioc a t := by ext x; simp; grind
  rw [intervalIntegral.integral_of_le (ha.trans hat),lateWeight,setIntegral_indicator measurableSet_Ioi,sets,
    ←intervalIntegral.integral_of_le hat]
  have flip := intervalIntegral.integral_comp_sub_left (f:=fun u : ℝ => u^(-(1/2:ℝ))) (a:=a) (b:=t) t
  rw [flip,sub_self,integral_rpow (Or.inl (by norm_num))]
  norm_num
  rw [Real.sqrt_eq_rpow]
  have eq : (t-a)^(1/2:ℝ) ≤ h^(1/2:ℝ) := Real.rpow_le_rpow (sub_nonneg.mpr hat) (by linarith) (by norm_num)
  linarith

theorem cut_integral {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    (∫ s in (0:ℝ)..t, cutWeight h t s) ≤ 4*Real.sqrt h := by
  have flip := intervalIntegral.integral_comp_sub_left (f:=fun u : ℝ => min u h*u^(-(3:ℝ)/2)) (a:=0) (b:=t) t
  simpa only [cutWeight,flip,sub_self,sub_zero] using singular_integral ht hh

end SurvivalDiffusion
end

section
open MeasureTheory Set Real intervalIntegral
open scoped NNReal Interval

namespace SurvivalDiffusion

private theorem window_integrals {a t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    IntervalIntegrable (cutWeight h t) volume 0 t ∧ IntervalIntegrable (lateWeight a t) volume 0 t := by
  let w (s : ℝ) := (t-s)^(-(1/2:ℝ))
  have p : IntervalIntegrable (fun u : ℝ => u^(-(1/2:ℝ))) volume 0 t := intervalIntegrable_rpow' (by norm_num)
  have ig : IntervalIntegrable w volume 0 t := by simpa [w] using (p.comp_sub_left t).symm
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at ig ⊢
    have ms : Measurable (cutWeight h t) := by unfold cutWeight; fun_prop
    apply ig.mono' ms.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have u := sub_pos.mpr hs.2
    rw [Real.norm_eq_abs,cutWeight,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (t-s)*(t-s)^(-(3:ℝ)/2) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = w s := by unfold w; rw [show -(3:ℝ)/2 = -(1/2:ℝ)-1 by norm_num,Real.rpow_sub_one u.ne']; field_simp
  · exact intervalIntegrable_iff.mpr (ig.def'.indicator measurableSet_Ioi)

theorem integrand_int {b F : ℝ → ℝ} (mb : Measurable b) (mF : Measurable F) {B : ℝ≥0}
    (bd : ∀ s, |b s| ≤ B) (hf : ∀ s, F s ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (integrand b F t) volume 0 t := by
  have ig := (clock_primitive mb (rate_meas mb mF) bd (rate_range hf) ht).1
  apply intervalIntegrable_iff.mpr
  apply ig.def'.bdd_mul (c:=1) mF.aestronglyMeasurable
  exact ae_of_all _ (fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (hf s).1]; exact (hf s).2)

/-- The difference between the two first-passage integral terms is at most
444 times the Gaussian constant, drift bound, survival error and square root
of the extension length. This estimate is uniform in the previous horizon. -/
theorem integral_difference {b F G : ℝ → ℝ} (mb : Measurable b) (mF : Measurable F) (mG : Measurable G)
    {B : ℝ≥0} (bd : ∀ s, |b s| ≤ B) (hf : ∀ s, F s ∈ Icc (0:ℝ) 1) (hg : ∀ s, G s ∈ Icc (0:ℝ) 1)
    {a h t e : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : 0 < t) (hh : 0 < h) (hth : t ≤ a+h) (he : 0 ≤ e)
    (agree : AgreeUntil F G a) (err : ∀ u ∈ Icc a t, |F u-G u| ≤ e) :
    |(∫ s in (0:ℝ)..t, integrand b F t s)-(∫ s in (0:ℝ)..t, integrand b G t s)| ≤
      444*normalConstant*B*Real.sqrt h*e := by
  have fI := integrand_int mb mF bd hf ht
  have gI := integrand_int mb mG bd hg ht
  obtain ⟨cw,lw⟩ := window_integrals (a:=a) ht hh
  let C := normalConstant*(B*e)
  have hC : 0 ≤ C := by unfold C normalConstant; positivity
  have major := ((cw.const_mul 104).add (lw.const_mul 14)).const_mul C
  rw [←intervalIntegral.integral_sub fI gI,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ?_
  refine (intervalIntegral.integral_mono_on_of_le_Ioo ht.le (fI.sub gI).norm major
    (fun s hs => pointwise_difference mb mF mG bd hf hg hat hth he agree err hs)).trans ?_
  change (∫ s in (0:ℝ)..t, C*(104*cutWeight h t s+14*lateWeight a t s)) ≤ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (cw.const_mul 104) (lw.const_mul 14),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have sum := add_le_add (mul_le_mul_of_nonneg_left (cut_integral ht.le hh) (by norm_num : (0:ℝ)≤104))
    (mul_le_mul_of_nonneg_left (late_integral ha hat hth) (by norm_num : (0:ℝ)≤14))
  exact (mul_le_mul_of_nonneg_left sum hC).trans_eq (by dsimp [C]; ring)

end SurvivalDiffusion
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SurvivalDiffusion

private theorem sq_weight (z : ℝ) : z ^ 2 * Real.exp (-(z ^ 2 / 2)) ≤ 2 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (z ^ 2 / 2)]

theorem normal_score_bound (z : ℝ) : |z| * Real.exp (-(z ^ 2 / 2)) ≤ 2 := by
  by_cases small : |z| ≤ 2
  · have e := Real.exp_le_one_iff.mpr (show -(z ^ 2 / 2) ≤ 0 by nlinarith [sq_nonneg z])
    nlinarith [mul_nonneg (abs_nonneg z) (sub_nonneg.mpr e)]
  · have one : 1 ≤ |z| := by linarith
    have h := mul_le_mul_of_nonneg_left one (abs_nonneg z)
    have h' : |z| ≤ z ^ 2 := by nlinarith [sq_abs z]
    exact (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans (sq_weight z)

theorem normal_score_tail {x d δ v h : ℝ} (hd : 0 < δ) (hx : δ ≤ x)
    (hD : |d| ≤ δ / 2) (hv : 0 < v) (hh : v ≤ h) :
    let z := (x + d) / Real.sqrt v
    |z| * Real.exp (-(z ^ 2 / 2)) ≤ 4 * Real.sqrt h / δ := by
  let z := (x + d) / Real.sqrt v
  have B := (abs_le.mp hD).1
  have xpos : 0 < x + d := by linarith
  have sv := Real.sqrt_pos.mpr hv
  have zpos : 0 < z := div_pos xpos sv
  change |z| * Real.exp (-(z ^ 2 / 2)) ≤ _
  calc
    _ ≤ 2 / z := by
      apply (le_div_iff₀ zpos).mpr
      rw [abs_of_pos zpos]
      nlinarith [sq_weight z]
    _ = 2 * Real.sqrt v / (x + d) := by
      dsimp [z]
      field_simp
    _ ≤ 4 * Real.sqrt h / δ := by
      apply (div_le_div_iff₀ xpos hd).mpr
      have hδ : δ ≤ 2 * (x + d) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hδ sv.le,
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh) xpos.le]

theorem small_initial_mass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (x : Ω → ℝ) (hx : Measurable x) (hpos : ∀ᵐ ω ∂P, 0 < x ω) :
    Tendsto (fun n : ℕ => (P {ω | x ω ≤ 1 / ((n : ℝ) + 1)}).toReal) atTop (𝓝 0) := by
  let S : ℕ → Set Ω := fun n => {ω | x ω ≤ 1 / ((n : ℝ) + 1)}
  have hm : Antitone S := by
    intro m n h ω hω
    change x ω ≤ 1 / ((n : ℝ) + 1) at hω
    change x ω ≤ 1 / ((m : ℝ) + 1)
    apply hω.trans
    apply one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ) + 1)
    exact add_le_add_left (Nat.cast_le.mpr h) 1
  have hs (n : ℕ) : NullMeasurableSet (S n) P :=
    (measurableSet_le hx measurable_const).nullMeasurableSet
  have zero : P (⋂ n, S n) = 0 := by
    apply measure_mono_null (t := {ω | ¬ 0 < x ω}) _ (ae_iff.mp hpos)
    intro ω hω pos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / x ω)
    have lower := (div_lt_iff₀ pos).mp hn
    have hi : x ω ≤ 1 / ((n : ℝ) + 1) := mem_iInter.mp hω n
    have upper := (le_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hi
    nlinarith
  have limit := tendsto_measure_iInter_atTop hs hm ⟨0, measure_ne_top P _⟩
  rw [zero] at limit
  simpa only [Function.comp_def, ENNReal.toReal_zero, S] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp limit

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace SurvivalDiffusion

def initialKernel (d v : ℝ) := normalCDF (-d*v^(-(1/2:ℝ)))

def score (d v : ℝ) := (d/Real.sqrt v)*Real.exp (-((d/Real.sqrt v)^2/2))

/-- The derivative of the Gaussian tail in its variance is controlled by its
standardized initial position, also when the initial law approaches zero. -/
theorem initial_kernel_deriv (d : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (initialKernel d) (normalConstant*score d v/(2*v)) v := by
  have full := gaussian_kernel_deriv (d:=fun _ => d) (v:=id) (b:=0) (q:= -1)
    (s:=v) (by simpa using hasDerivAt_const v d) (by simpa using hasDerivAt_id v) hv
  apply full.congr_deriv
  simp only [id_eq]
  unfold score kernelSlope gaussianFactor
  have power : v^(-(3/2:ℝ)) = (Real.sqrt v)⁻¹/v := by
    rw [show -(3/2:ℝ) = -(1/2:ℝ)-1 by norm_num,Real.rpow_sub_one hv.ne',Real.rpow_neg hv.le,←Real.sqrt_eq_rpow]
  have ratio : (d/Real.sqrt v)^2/2 = d^2/2/v := by
    rw [div_pow,Real.sq_sqrt hv.le]; ring
  rw [power,ratio]
  ring

theorem initial_variance_change {d v w t M : ℝ} (ht : 0 < t)
    (hv : v ∈ Icc (t/4) t) (hw : w ∈ Icc (t/4) t)
    (bd : ∀ l ∈ Icc (t/4) t, |score d l| ≤ M) :
    |initialKernel d v-initialKernel d w| ≤ (2*normalConstant*M/t)*|v-w| := by
  have hC : 0 ≤ normalConstant := by unfold normalConstant; positivity
  have oneSide {a z : ℝ} (h : a ≤ z) (ha : t/4 ≤ a) (hz : z ≤ t) :
      |initialKernel d z-initialKernel d a| ≤ (2*normalConstant*M/t)*(z-a) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' (f':=fun l => normalConstant*score d l/(2*l)) (a:=a) (b:=z)
      (fun l hl => (initial_kernel_deriv d (by linarith [hl.1])).hasDerivWithinAt) _ z (right_mem_Icc.mpr h)
    intro l hl
    have low := ha.trans hl.1
    have pos : 0 < l := by linarith
    have sm := bd l ⟨low,hl.2.le.trans hz⟩
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hC,abs_of_pos (by positivity : 0 < 2*l)]
    apply (div_le_div_iff₀ (by positivity) ht).mpr
    calc
      normalConstant * |score d l| * t ≤ normalConstant*M*t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sm hC) ht.le
      _ ≤ normalConstant*M*(4*l) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC ((abs_nonneg _).trans sm))
      _ = _ := by ring
  rcases le_total w v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide h hw.1 hv.2
  · rw [abs_sub_comm (initialKernel d v),abs_sub_comm v,abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide h hv.1 hw.2

theorem score_bound (d v : ℝ) : |score d v| ≤ 2 := by
  rw [score,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact normal_score_bound _

theorem score_tail {x d δ v h : ℝ} (hd : 0 < δ) (hx : δ ≤ x) (hD : |d| ≤ δ/2) (hv : 0 < v) (hh : v ≤ h) :
    |score (x+d) v| ≤ 4*Real.sqrt h/δ := by
  rw [score,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact normal_score_tail hd hx hD hv hh

def initialMix (ν : Measure ℝ) (d v : ℝ) := ∫ x, initialKernel (x+d) v ∂ν

theorem kernel_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (d v : ℝ) :
    Integrable (fun x => initialKernel (x+d) v) ν := by
  have cont : Continuous normalCDF := continuous_iff_continuousAt.mpr fun t => (normalCDF_deriv t).continuousAt
  have ms : Measurable (fun x => initialKernel (x+d) v) := cont.measurable.comp (by fun_prop)
  exact (integrable_const (1:ℝ)).mono' ms.aestronglyMeasurable (ae_of_all _ fun x => by
    change |(gaussianReal 0 1).real (Iic _)| ≤ 1
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- Integrate a pointwise score envelope. The bound scales with its actual
expectation under the arbitrary starting distribution. -/
theorem initial_mix_change {ν : Measure ℝ} [IsProbabilityMeasure ν] {d v w t : ℝ}
    (ht : 0 < t) (hv : v ∈ Icc (t/4) t) (hw : w ∈ Icc (t/4) t)
    (M : ℝ → ℝ) (ig : Integrable M ν)
    (bound : ∀ x l, l ∈ Icc (t/4) t → |score (x+d) l| ≤ M x) :
    |initialMix ν d v-initialMix ν d w| ≤ (2*normalConstant/t*|v-w|)*(∫ x, M x ∂ν) := by
  unfold initialMix
  rw [←integral_sub (kernel_integrable ν d v) (kernel_integrable ν d w),←integral_const_mul]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm (fun x => initialKernel (x+d) v-initialKernel (x+d) w)).trans
  apply integral_mono ((kernel_integrable ν d v).sub (kernel_integrable ν d w)).norm (ig.const_mul _)
  intro x
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using (initial_variance_change ht hv hw (bound x)).trans_eq (by ring)
end SurvivalDiffusion
end

section
open MeasureTheory Set Real Filter
open scoped Topology

namespace SurvivalDiffusion

theorem normalConstant_pos : 0 < normalConstant := by unfold normalConstant; positivity

/-- Near zero, split the initial law at a fixed positive threshold. The small
initial-mass term and the square-root term can both be made arbitrarily small. -/
theorem initial_mix_early (ν : Measure ℝ) [IsProbabilityMeasure ν] {d v w t h e δ : ℝ}
    (ht : 0 < t) (hth : t ≤ h) (he : 0 ≤ e) (hδ : 0 < δ) (hd : |d| ≤ δ/2)
    (hv : v ∈ Icc (t/4) t) (hw : w ∈ Icc (t/4) t) (dv : |v-w| ≤ 2*e*t) :
    |initialMix ν d v-initialMix ν d w| ≤
      4*normalConstant*(2*ν.real (Iic δ)+4*Real.sqrt h/δ)*e := by
  let c := 4*Real.sqrt h/δ
  let M := fun x : ℝ => (Iic δ).indicator (fun _ => (2:ℝ)) x + c
  have hc : 0 ≤ c := by unfold c; positivity
  have cpos := normalConstant_pos.le
  have ind := (integrable_const (μ:=ν) (2:ℝ)).indicator (s:=Iic δ) measurableSet_Iic
  have ig : Integrable M ν := ind.add (integrable_const c)
  have bound (x l : ℝ) (hl : l ∈ Icc (t/4) t) : |score (x+d) l| ≤ M x := by
    by_cases small : x ≤ δ
    · simpa [M,Set.indicator,small] using (show |score (x+d) l| ≤ 2+c by linarith [score_bound (x+d) l])
    · have hpos : 0 < l := by linarith [hl.1]
      simpa [M,Set.indicator,small,c] using score_tail hδ (le_of_not_ge small) hd hpos (hl.2.trans hth)
  have mass : (∫ x, M x ∂ν) = 2*ν.real (Iic δ)+c := by
    rw [show (∫ x, M x ∂ν) = (∫ x, (Iic δ).indicator (fun _ => (2:ℝ)) x ∂ν) + ∫ _,c ∂ν
      from integral_add ind (integrable_const c),integral_indicator_const _ measurableSet_Iic,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_comm]
  have change := initial_mix_change ht hv hw M ig bound
  rw [mass] at change
  apply change.trans
  have cap := mul_le_mul_of_nonneg_left dv (by positivity : 0 ≤ 2*normalConstant/t)
  refine (mul_le_mul_of_nonneg_right cap (by positivity)).trans_eq ?_
  dsimp [c]
  field_simp
  ring

theorem initial_mix_later (ν : Measure ℝ) [IsProbabilityMeasure ν] {d v w t a h e : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (hh : 0 ≤ h) (he : 0 ≤ e)
    (hv : v ∈ Icc (t/4) t) (hw : w ∈ Icc (t/4) t) (dv : |v-w| ≤ 2*e*h) :
    |initialMix ν d v-initialMix ν d w| ≤ (8*normalConstant*h/a)*e := by
  have tpos := ha.trans_le hat
  have cp := normalConstant_pos.le
  have change := initial_mix_change (ν:=ν) (d:=d) tpos hv hw (fun _ => (2:ℝ)) (integrable_const 2) (fun x l _ => score_bound _ _)
  rw [integral_const,probReal_univ,one_smul] at change
  apply change.trans
  have cap := mul_le_mul_of_nonneg_left dv (by positivity : 0 ≤ 2*normalConstant/t)
  refine (mul_le_mul_of_nonneg_right cap (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [show 2*normalConstant/t*(2*e*h)*2 = (8*normalConstant*h*e)/t by ring,
    show 8*normalConstant*h/a*e = (8*normalConstant*h*e)/a by ring]
  exact div_le_div_of_nonneg_left (by positivity) ha hat

end SurvivalDiffusion
end

section
open MeasureTheory Set Real Filter
open scoped NNReal Interval Topology

namespace SurvivalDiffusion

structure VolterraSolution (ν : Measure ℝ) (b F : ℝ → ℝ) : Prop where
  measurable : Measurable F
  range : ∀ s, F s ∈ Icc (0:ℝ) 1
  zero : F 0 = 0
  equation : ∀ t, 0 < t → F t/2 =
    initialMix ν (primitive b t) (primitive (rate b F) t) + ∫ s in (0:ℝ)..t, integrand b F t s

theorem primitive_zero (g : ℝ → ℝ) : primitive g 0 = 0 := by simp [primitive]

private theorem at_time {b F G : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (mb : Measurable b) {B : ℝ≥0} (bd : ∀ s, |b s| ≤ B)
    (Fsol : VolterraSolution ν b F) (Gsol : VolterraSolution ν b G)
    {a h t e K : ℝ} (ha : 0 ≤ a) (hat : a < t) (hh : 0 < h) (hth : t ≤ a+h) (he : 0 ≤ e)
    (agree : AgreeUntil F G a) (err : ∀ u ∈ Icc a t, |F u-G u| ≤ e)
    (init : |initialMix ν (primitive b t) (primitive (rate b F) t) -
             initialMix ν (primitive b t) (primitive (rate b G) t)| ≤ K*e) :
    |F t-G t|/2 ≤ (K+444*normalConstant*B*Real.sqrt h)*e := by
  have ht := ha.trans_lt hat
  have diff := integral_difference mb Fsol.measurable Gsol.measurable bd Fsol.range Gsol.range ha hat.le ht hh hth he agree err
  have eq := sub_eq_sub_iff_add_eq_add.mp (show F t/2-G t/2 = _ from congrArg₂ (·-·) (Fsol.equation t ht) (Gsol.equation t ht))
  rw [←abs_of_pos (by norm_num : (0:ℝ)<2),←abs_div,
    show (F t-G t)/2 =
      (initialMix ν (primitive b t) (primitive (rate b F) t)-initialMix ν (primitive b t) (primitive (rate b G) t)) +
      ((∫ s in (0:ℝ)..t, integrand b F t s)-(∫ s in (0:ℝ)..t, integrand b G t s)) by linarith]
  exact (abs_add_le ..).trans ((add_le_add init diff).trans_eq (by ring))

private theorem total_clock_change {b F G : ℝ → ℝ} {ν : Measure ℝ} (mb : Measurable b)
    (Fsol : VolterraSolution ν b F) (Gsol : VolterraSolution ν b G)
    {a h t e : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hth : t ≤ a+h) (he : 0 ≤ e)
    (agree : AgreeUntil F G a) (err : ∀ u ∈ Icc a t, |F u-G u| ≤ e) :
    |primitive (rate b F) t-primitive (rate b G) t| ≤ 2*e*min t h := by
  have out := variance_window mb Fsol.measurable Gsol.measurable Fsol.range Gsol.range hat hth he agree err
    (s:=0) ⟨le_rfl,ha.trans hat⟩
  simpa only [primitive_zero,sub_zero] using out

private theorem total_clock_range {b F : ℝ → ℝ} {ν : Measure ℝ}
    (mb : Measurable b) (Fsol : VolterraSolution ν b F) {t : ℝ} (ht : 0 ≤ t) :
    primitive (rate b F) t ∈ Icc (t/4) t := by
  simpa [primitive_zero] using primitive_rate_range (rate_meas mb Fsol.measurable) (rate_range Fsol.range) ht

/-- A uniform short-interval estimate forces exact equality. No assumption
about attainment of the supremum or smoothness of the distribution is used. -/
theorem extend_agreement {F G : ℝ → ℝ} (hf : ∀ s, F s ∈ Icc (0:ℝ) 1)
    (hg : ∀ s, G s ∈ Icc (0:ℝ) 1) {a h k : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (agree : AgreeUntil F G a) (hk : k < 1/2)
    (bound : ∀ e, 0 ≤ e → (∀ u ∈ Icc a (a+h), |F u-G u| ≤ e) →
      ∀ t ∈ Ioc a (a+h), |F t-G t|/2 ≤ k*e) :
    AgreeUntil F G (a+h) := by
  let S := (fun s => |F s-G s|) '' Icc a (a+h)
  have incl (s : ℝ) (h : s ∈ Icc a (a+h)) : |F s-G s| ∈ S := mem_image_of_mem _ h
  have atA : a ∈ Icc a (a+h) := ⟨le_rfl,by linarith⟩
  have ne : S.Nonempty := ⟨_,incl a atA⟩
  have bdd : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨t,_,rfl⟩
    apply abs_le.mpr
    constructor <;> linarith [(hf t).1,(hf t).2,(hg t).1,(hg t).2]
  let e := sSup S
  have cap (u : ℝ) (h : u ∈ Icc a (a+h)) : |F u-G u| ≤ e := le_csSup bdd (incl u h)
  have he := (abs_nonneg _).trans (cap a atA)
  have e0 : e = 0 := by
    by_contra hn
    have ep := lt_of_le_of_ne he (Ne.symm hn)
    have squeeze : e ≤ max 0 (2*k*e) := by
      apply csSup_le ne
      rintro _ ⟨t,ht,rfl⟩
      change |F t-G t| ≤ max 0 (2*k*e)
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [←h,agree a ha le_rfl,sub_self,abs_zero]; exact le_max_left _ _
      · exact le_trans (by linarith [bound e he cap t ⟨h,ht.2⟩]) (le_max_right _ _)
    have less : max 0 (2*k*e) < e := max_lt ep (by nlinarith [mul_pos (sub_pos.mpr hk) ep])
    exact (not_lt_of_ge squeeze) less
  intro t ht upper
  by_cases old : t ≤ a
  · exact agree t ht old
  · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (e0 ▸ cap t ⟨(le_of_not_ge old),upper⟩) (abs_nonneg _)))

theorem initial_agreement {b F G : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (mb : Measurable b) {B : ℝ≥0} (bd : ∀ s, |b s| ≤ B)
    (Fsol : VolterraSolution ν b F) (Gsol : VolterraSolution ν b G)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (bh : B*h ≤ δ/2)
    (hk : 4*normalConstant*(2*ν.real (Iic δ)+4*Real.sqrt h/δ)+444*normalConstant*B*Real.sqrt h < 1/2) :
    AgreeUntil F G h := by
  have zero : AgreeUntil F G 0 := fun t h₁ h₂ => by obtain rfl := le_antisymm h₂ h₁; rw [Fsol.zero,Gsol.zero]
  rw [←zero_add h]
  apply extend_agreement Fsol.range Gsol.range le_rfl hh zero hk
  intro e he err t ht
  simp only [zero_add] at ht err
  have errT (u : ℝ) (hu : u ∈ Icc 0 t) := err u ⟨hu.1,hu.2.trans ht.2⟩
  have drift : |primitive b t| ≤ δ/2 := by
    have est := (primitive_lip mb bd).dist_le_mul t 0
    rw [Real.dist_eq,Real.dist_eq,primitive_zero,sub_zero,sub_zero,abs_of_pos ht.1] at est
    exact est.trans ((mul_le_mul_of_nonneg_left ht.2 B.coe_nonneg).trans bh)
  have clock := total_clock_change mb Fsol Gsol (a:=0) le_rfl ht.1.le (h:=h) (by linarith [ht.2]) he zero errT
  rw [min_eq_left ht.2] at clock
  exact at_time mb bd Fsol Gsol le_rfl ht.1 hh (by simpa using ht.2) he zero errT
    (initial_mix_early ν ht.1 ht.2 he hδ drift (total_clock_range mb Fsol ht.1.le) (total_clock_range mb Gsol ht.1.le) clock)

theorem later_agreement {b F G : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (mb : Measurable b) {B : ℝ≥0} (bd : ∀ s, |b s| ≤ B)
    (Fsol : VolterraSolution ν b F) (Gsol : VolterraSolution ν b G)
    {a₀ a h : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hh : 0 < h) (agree : AgreeUntil F G a)
    (hk : 8*normalConstant*h/a₀+444*normalConstant*B*Real.sqrt h < 1/2) :
    AgreeUntil F G (a+h) := by
  apply extend_agreement Fsol.range Gsol.range (ha₀.le.trans ha) hh agree hk
  intro e he err t ht
  have ht0 := (ha₀.trans_le ha).trans ht.1
  have errT (u : ℝ) (hu : u ∈ Icc a t) := err u ⟨hu.1,hu.2.trans ht.2⟩
  have clock := total_clock_change mb Fsol Gsol (ha₀.le.trans ha) ht.1.le ht.2 he agree errT
  apply at_time mb bd Fsol Gsol (ha₀.le.trans ha) ht.1 hh ht.2 he agree errT
  apply initial_mix_later ν ha₀ (ha.trans ht.1.le) hh.le he
    (total_clock_range mb Fsol ht0.le) (total_clock_range mb Gsol ht0.le)
  exact clock.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

end SurvivalDiffusion
end

section
open MeasureTheory Set Real Filter
open scoped NNReal Topology

namespace SurvivalDiffusion

/-- Two survival distribution functions solving the integral equation with the
same positive initial law and bounded measurable drift coincide at all times. -/
theorem volterra_unique {b F G : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (pos : ∀ᵐ x ∂ν, 0 < x) (mb : Measurable b) {B : ℝ≥0} (bd : ∀ s, |b s| ≤ B)
    (Fsol : VolterraSolution ν b F) (Gsol : VolterraSolution ν b G) :
    ∀ t, 0 ≤ t → F t = G t := by
  let C := normalConstant
  have sm := small_initial_mass ν id measurable_id pos
  have sm' : Tendsto (fun n : ℕ => 4*C*(2*ν.real (Iic (1/((n:ℝ)+1))))) atTop (𝓝 0) := by
    simpa [measureReal_def,id_def,Set.Iic_def] using (tendsto_const_nhds (x:=4*C)).mul ((tendsto_const_nhds (x:=(2:ℝ))).mul sm)
  obtain ⟨n,hn⟩ := (sm'.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))).exists
  let δ : ℝ := 1/((n:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  let K (h : ℝ) := 4*C*(2*ν.real (Iic δ)+4*Real.sqrt h/δ)+444*C*B*Real.sqrt h
  have K0 : K 0 < 1/2 := by simpa [K,δ] using hn
  have Kcont : Continuous K := by unfold K; fun_prop
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), K h < 1/2 :=
    (Kcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds K0)
  have drift : ∀ᶠ h in 𝓝[>] (0:ℝ), B*h < δ/2 := by
    have hlim : Tendsto (fun h : ℝ => (B:ℝ)*h) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=(B:ℝ))).mul (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    exact hlim.eventually (eventually_lt_nhds (by positivity))
  have right : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨a,ha,haK,haD⟩ := (right.and (small.and drift)).exists
  have initial := initial_agreement mb bd Fsol Gsol ha hδ haD.le haK
  apply agree_all initial
  intro T aT
  let L (h : ℝ) := 8*C*h/a+444*C*B*Real.sqrt h
  have L0 : L 0 < 1/2 := by norm_num [L]
  have lcont : Continuous L := by unfold L; fun_prop
  have event : ∀ᶠ h in 𝓝[>] (0:ℝ), L h < 1/2 :=
    (lcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds L0)
  obtain ⟨h,hh,hl⟩ := (right.and event).exists
  refine ⟨h,hh,?_⟩
  intro s lower _ ag u ulo upper
  exact later_agreement mb bd Fsol Gsol ha lower hh ag hl u ulo (upper.trans (min_le_right _ _))

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SurvivalDiffusion

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}

/-- The new Brownian increment, even given the independent start and all sampled past values. -/
theorem past_increment_law (hx : AEMeasurable x P) (hW : IsBrownianReal W P)
    (hind : IndepFun x (fun ω t => W t ω) P) (s δ : ℝ≥0)
    (times : ι → ℝ≥0) (ht : ∀ i, times i ≤ s) :
    HasLaw (fun ω => ((x ω, fun i => W (times i) ω), W (s+δ) ω - W s ω))
      (((P.map x).prod (P.map (fun ω i => W (times i) ω))).prod (gaussianReal 0 δ)) P := by
  let past (ω : Ω) (i : ι) := W (times i) ω
  let next (ω : Ω) := W (s+δ) ω - W s ω
  have hp : AEMeasurable past P := aemeasurable_pi_lambda _ (fun i => hW.aemeasurable _)
  have pastLaw : HasLaw past (P.map past) P := ⟨hp, rfl⟩
  have nextLaw : HasLaw next (gaussianReal 0 δ) P := (hW.shift s).hasLaw_eval δ
  have separate : IndepFun past next P :=
    (hW.indepFun_shift s).symm.comp
      (measurable_pi_lambda (fun z i => z (⟨times i, ht i⟩ : Iic s)) (fun _ => measurable_pi_apply _))
      (measurable_pi_apply δ)
  have joint := separate.hasLaw_prod pastLaw nextLaw
  have startSeparate : IndepFun x (fun ω => (past ω, next ω)) P :=
    hind.comp measurable_id ((measurable_pi_lambda
      (fun z i => z (times i)) (fun _ => measurable_pi_apply _)).prodMk
        ((measurable_pi_apply (s+δ)).sub (measurable_pi_apply s)))
  have startLaw : HasLaw x (P.map x) P := ⟨hx, rfl⟩
  have triple := startSeparate.hasLaw_prod startLaw joint
  have reassoc := (measurePreserving_prodAssoc (P.map x) (P.map past) (gaussianReal 0 δ))
  exact ((MeasurePreserving.symm MeasurableEquiv.prodAssoc reassoc).hasLaw).comp triple

/-- The probability on any selected past event, with a threshold determined by that past. -/
theorem past_increment_tail (hx : AEMeasurable x P) (hW : IsBrownianReal W P)
    (hind : IndepFun x (fun ω t => W t ω) P) (s δ : ℝ≥0)
    (times : ι → ℝ≥0) (ht : ∀ i, times i ≤ s)
    (event : Set (ℝ × (ι → ℝ))) (hm : MeasurableSet event)
    (threshold : ℝ × (ι → ℝ) → ℝ) (hf : Measurable threshold) :
    P {ω | (x ω, fun i => W (times i) ω) ∈ event ∧
        W (s+δ) ω - W s ω ≤ threshold (x ω, fun i => W (times i) ω)} =
      ∫⁻ p in event, gaussianReal 0 δ (Iic (threshold p))
        ∂((P.map x).prod (P.map (fun ω i => W (times i) ω))) := by
  let past := (P.map x).prod (P.map (fun ω i => W (times i) ω))
  let subgraph := {p : (ℝ × (ι → ℝ)) × ℝ | p.1 ∈ event ∧ p.2 ≤ threshold p.1}
  have measurableSubgraph : MeasurableSet subgraph :=
    (measurable_fst hm).inter (measurableSet_le measurable_snd (hf.comp measurable_fst))
  have law := (past_increment_law hx hW hind s δ times ht).measure_eq
    (p := fun p => p ∈ subgraph) measurableSubgraph
  refine law.trans ?_
  change (past.prod (gaussianReal 0 δ)) subgraph = _
  rw [Measure.prod_apply measurableSubgraph, ← lintegral_indicator hm]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ event
  · rw [indicator_of_mem hp]
    congr 1
    ext z
    change (p ∈ event ∧ z ≤ threshold p) ↔ z ≤ threshold p
    simp [hp]
  · rw [indicator_of_notMem hp]
    have emptySection : Prod.mk p ⁻¹' subgraph = ∅ := by
      ext z
      change (p ∈ event ∧ z ≤ threshold p) ↔ False
      simp [hp]
    rw [emptySection, measure_empty]

/-- The probability of a nonpositive terminal position on a grid cell selected
from its past, expressed on the original path space. The sampled endpoint
is explicitly included in that past. -/
theorem terminal_tail_on_cell (hx : AEMeasurable x P) (hW : IsBrownianReal W P)
    (hind : IndepFun x (fun ω t => W t ω) P) (s δ : ℝ≥0)
    (times : ι → ℝ≥0) (ht : ∀ i, times i ≤ s) (e : ι) (he : times e = s)
    (event : Set (ℝ × (ι → ℝ))) (hm : MeasurableSet event) (d : ℝ) :
    let data := fun ω => (x ω, fun i => W (times i) ω)
    P {ω | data ω ∈ event ∧ x ω + d + W (s+δ) ω ≤ 0} =
      ∫⁻ ω, event.indicator
        (fun z : ℝ × (ι → ℝ) => gaussianReal 0 δ (Iic (-z.1-d-z.2 e))) (data ω) ∂P := by
  let data := fun ω => (x ω, fun i => W (times i) ω)
  let bound := fun z : ℝ × (ι → ℝ) => -z.1-d-z.2 e
  have hb : Measurable bound := (measurable_fst.neg.sub_const d).sub
    ((measurable_pi_apply e).comp measurable_snd)
  have past := past_increment_tail hx hW hind s δ times ht event hm bound hb
  have equal : {ω | data ω ∈ event ∧ x ω + d + W (s+δ) ω ≤ 0} =
      {ω | data ω ∈ event ∧ W (s+δ) ω - W s ω ≤ bound (data ω)} := by
    ext ω
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    change x ω + d + W (s+δ) ω ≤ 0 ↔ W (s+δ) ω - W s ω ≤ -x ω-d-W (times e) ω
    rw [he]
    constructor <;> intro h <;> linarith
  change P {ω | data ω ∈ event ∧ x ω + d + W (s+δ) ω ≤ 0} = _
  rw [equal, past, ← lintegral_indicator hm]
  have sep := hind.comp measurable_id (measurable_pi_lambda
    (fun z : ℝ≥0 → ℝ => fun i => z (times i)) (fun _ => measurable_pi_apply _))
  have paired : HasLaw data ((P.map x).prod (P.map (fun ω i => W (times i) ω))) P :=
    sep.hasLaw_prod ⟨hx,rfl⟩ ⟨aemeasurable_pi_lambda _ (fun i => hW.aemeasurable _),rfl⟩
  have measurableTail : Measurable (fun z => gaussianReal 0 δ (Iic (bound z))) := by
    have hh : MeasurableSet {z : (ℝ × (ι → ℝ)) × ℝ | z.2 ≤ bound z.1} :=
      measurableSet_le measurable_snd (hb.comp measurable_fst)
    exact measurable_measure_prodMk_left (ν := gaussianReal 0 δ) hh
  exact (paired.lintegral_comp (measurableTail.indicator hm).aemeasurable).symm

end SurvivalDiffusion
end

section
open Set MeasureTheory
open scoped NNReal

namespace SurvivalDiffusion

/-- An everywhere positive continuous path on a compact interval has a uniform
positive rational margin, which can be tested on a single countable dense set. -/
theorem positive_iff_samples {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {samples : ℕ → T} (dense : DenseRange samples) {f : T → ℝ} (hf : Continuous f) :
    (∀ t, 0 < f t) ↔ ∃ n : ℕ, ∀ k : ℕ, (1 : ℝ) / (n+1) ≤ f (samples k) := by
  constructor
  · intro h
    obtain ⟨t, _, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set T).Nonempty) hf.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h t)
    exact ⟨n, fun k => hn.le.trans (hmin (mem_univ (samples k)))⟩
  · rintro ⟨n, h⟩ t
    have threshold : 0 < (1 : ℝ) / (n+1) := by positivity
    apply threshold.trans_le
    exact dense.induction_on (p := fun s => 1 / ((n:ℝ)+1) ≤ f s) t (isClosed_le continuous_const hf) h

/-- The survival predicate on the sampled path is a measurable subset of sequence space. -/
theorem measurable_survival_samples :
    MeasurableSet {v : ℕ → ℝ | ∃ n : ℕ, ∀ k : ℕ, (1 : ℝ)/(n+1) ≤ v k} := by
  simp only [ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k =>
    measurableSet_le measurable_const (measurable_pi_apply k)

/-- The actual sample data include a random initial position and deterministic drift. -/
def survivesData {T : Type*} (q : ℕ → T) (drift : T → ℝ) : Set (ℝ × (ℕ → ℝ)) :=
  {p | ∃ n : ℕ, ∀ k : ℕ, (1 : ℝ)/(n+1) ≤ p.1 + drift (q k) + p.2 k}

theorem measurable_survivesData {T : Type*} (q : ℕ → T) (drift : T → ℝ) :
    MeasurableSet (survivesData q drift) := by
  apply (show Measurable (fun p : ℝ × (ℕ → ℝ) => fun k => p.1 + drift (q k) + p.2 k) from ?_)
    measurable_survival_samples
  exact measurable_pi_lambda _ fun k => (measurable_fst.add_const _).add ((measurable_pi_apply k).comp measurable_snd)

theorem brownian_survives_iff {T Ω : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : ProbabilityTheory.IsBrownianReal W P) {q : ℕ → T} (hq : DenseRange q)
    {clock : T → ℝ≥0} (hc : Continuous clock) {drift : T → ℝ} (hd : Continuous drift)
    (x : Ω → ℝ) :
    ∀ᵐ ω ∂P, (∀ t, 0 < x ω + drift t + W (clock t) ω) ↔
      (x ω, fun k => W (clock (q k)) ω) ∈ survivesData q drift := by
  filter_upwards [hW.cont] with ω path
  exact positive_iff_samples hq ((continuous_const.add hd).add (path.comp hc))

end SurvivalDiffusion
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SurvivalDiffusion

/-- Left-window observations, right-window observations, and the right endpoint. -/
private abbrev Samples := Option (Sum ℕ ℕ)

private def cellEvent {L R : Type*} (q : ℕ → L) (r : ℕ → R) (a : L → ℝ) (b : R → ℝ) :
    Set (ℝ × (Samples → ℝ)) :=
  {z | (z.1, fun i => z.2 (some (.inl i))) ∈ survivesData q a ∧
       (z.1, fun i => z.2 (some (.inr i))) ∉ survivesData r b}

private theorem measurable_cellEvent {L R : Type*} (q : ℕ → L) (r : ℕ → R)
    (a : L → ℝ) (b : R → ℝ) : MeasurableSet (cellEvent q r a b) := by
  let left (z : ℝ × (Samples → ℝ)) := (z.1, fun i => z.2 (some (.inl i)))
  let right (z : ℝ × (Samples → ℝ)) := (z.1, fun i => z.2 (some (.inr i)))
  have ml : Measurable left := measurable_fst.prodMk (measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp measurable_snd)
  have mr : Measurable right := measurable_fst.prodMk (measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp measurable_snd)
  exact (ml (measurable_survivesData q a)).inter (mr (measurable_survivesData r b)).compl

/-- Applied to nested compact intervals [0,l] and [0,r], the event means that
the first hit lies in (l,r]. Its terminal Gaussian tail is integrated on
the actual probability space and permits a random independent starting value. -/
theorem first_hit_cell_tail {Ω L R : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace L] [CompactSpace L] [Nonempty L]
    [TopologicalSpace R] [CompactSpace R] [Nonempty R]
    {x : Ω → ℝ} (hx : AEMeasurable x P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P)
    {q : ℕ → L} {r : ℕ → R} (hq : DenseRange q) (hr : DenseRange r)
    {v : L → ℝ≥0} {w : R → ℝ≥0} (hv : Continuous v) (hw : Continuous w)
    {a : L → ℝ} {b : R → ℝ} (ha : Continuous a) (hb : Continuous b)
    (s δ : ℝ≥0) (lv : ∀ i, v (q i) ≤ s) (lw : ∀ i, w (r i) ≤ s) (d : ℝ) :
    let cell := {ω | (∀ u, 0 < x ω + a u + W (v u) ω) ∧
                     ¬ (∀ u, 0 < x ω + b u + W (w u) ω)}
    P {ω | ω ∈ cell ∧ x ω + d + W (s+δ) ω ≤ 0} =
      ∫⁻ ω, cell.indicator (fun z => gaussianReal 0 δ (Iic (-x z-d-W s z))) ω ∂P := by
  classical
  let times : Samples → ℝ≥0
    | none => s
    | some (.inl i) => v (q i)
    | some (.inr i) => w (r i)
  have ht (i : Samples) : times i ≤ s := by
    rcases i with _ | (i | i)
    · exact le_rfl
    · exact lv i
    · exact lw i
  let event := cellEvent q r a b
  let data (ω : Ω) := (x ω, fun i => W (times i) ω)
  let cell := {ω | (∀ u, 0 < x ω + a u + W (v u) ω) ∧ ¬ (∀ u, 0 < x ω + b u + W (w u) ω)}
  have same : ∀ᵐ ω ∂P, ω ∈ cell ↔ data ω ∈ event := by
    filter_upwards [brownian_survives_iff hW hq hv ha x, brownian_survives_iff hW hr hw hb x]
      with ω hl hr'
    exact and_congr hl (not_congr hr')
  have measureEq :
      P {ω | ω ∈ cell ∧ x ω+d+W (s+δ) ω ≤ 0} =
      P {ω | data ω ∈ event ∧ x ω+d+W (s+δ) ω ≤ 0} := by
    apply measure_congr
    filter_upwards [same] with ω eq
    exact propext (and_congr_left' eq)
  change P {ω | ω ∈ cell ∧ x ω+d+W (s+δ) ω ≤ 0} = _
  rw [measureEq, terminal_tail_on_cell hx hW hind s δ times ht none rfl event
    (measurable_cellEvent q r a b) d]
  apply lintegral_congr_ae
  filter_upwards [same] with ω eq
  by_cases h : ω ∈ cell
  · rw [indicator_of_mem (eq.mp h), indicator_of_mem h]
  · rw [indicator_of_notMem (fun a => h (eq.mpr a)), indicator_of_notMem h]

/-- Sum the cell probabilities, allowing a null exceptional set at either endpoint. -/
theorem sum_first_hit_cells {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (alive : ℕ → Set Ω) (down : Antitone alive) (meas : ∀ i, NullMeasurableSet (alive i) P)
    (terminal : Set Ω) (ht : NullMeasurableSet terminal P) (n : ℕ)
    (start : ∀ᵐ ω ∂P, ω ∈ alive 0) (finish : ∀ᵐ ω ∂P, ω ∈ terminal → ω ∉ alive n) :
    P terminal = ∑ i : Fin n, P ((alive i.val \ alive (i.val+1)) ∩ terminal) := by
  classical
  let piece (i : Fin n) := (alive i.val \ alive (i.val+1)) ∩ terminal
  have nonoverlap : Pairwise (Function.onFun Disjoint piece) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact hi.1.2 (down (show i.val+1 ≤ j.val from lt) hj.1.1)
    · exact hj.1.2 (down (show j.val+1 ≤ i.val from gt) hi.1.1)
  have covers : terminal =ᵐ[P] ⋃ i, piece i := by
    filter_upwards [start,finish] with ω h0 hn
    apply propext
    constructor
    · intro he
      have someHit : ∃ k, ω ∉ alive k := ⟨n,hn he⟩
      let k := Nat.find someHit
      have hk : ω ∉ alive k := Nat.find_spec someHit
      have pos : 0 < k := Nat.pos_of_ne_zero (fun e => hk (e ▸ h0))
      have below : k ≤ n := Nat.find_min' someHit (hn he)
      let i : Fin n := ⟨k-1, by omega⟩
      apply mem_iUnion.mpr
      refine ⟨i, ⟨?_,?_⟩,he⟩
      · exact not_not.mp (Nat.find_min someHit (show i.val < k by dsimp [i]; omega))
      · simpa only [show i.val+1=k by dsimp [i]; omega] using hk
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hi.2
  rw [measure_congr covers, measure_iUnion₀ (nonoverlap.mono fun _ _ h => h.aedisjoint)
    (fun i => ((meas i.val).diff (meas (i.val+1))).inter ht), tsum_fintype]

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SurvivalDiffusion

theorem nullMeasurable_survival {Ω L : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace L] [CompactSpace L] [Nonempty L] {x : Ω → ℝ} (hx : AEMeasurable x P)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {q : ℕ → L} (hq : DenseRange q)
    {v : L → ℝ≥0} (hv : Continuous v) {a : L → ℝ} (ha : Continuous a) :
    NullMeasurableSet {ω | ∀ u, 0 < x ω+a u+W (v u) ω} P := by
  have hdata := hx.prodMk (aemeasurable_pi_lambda _ fun i => hW.aemeasurable (v (q i)))
  apply (hdata.nullMeasurable (measurable_survivesData q a)).congr
  filter_upwards [brownian_survives_iff hW hq hv ha x] with ω eq
  exact propext eq.symm

theorem real_cell_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {cell event : Set Ω}
    (hc : NullMeasurableSet cell P) {g : Ω → ℝ≥0∞} (mg : AEMeasurable g P) (fin : ∀ ω, g ω < ∞)
    (law : P event = ∫⁻ ω, cell.indicator g ω ∂P) :
    P.real event = ∫ ω in cell, (g ω).toReal ∂P := by
  rw [measureReal_def,law,lintegral_indicator₀ hc]
  exact (integral_toReal mg.restrict (ae_of_all _ fin)).symm

theorem first_hit_cell_real {Ω L R : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace L] [CompactSpace L] [Nonempty L]
    [TopologicalSpace R] [CompactSpace R] [Nonempty R]
    {x : Ω → ℝ} (hx : AEMeasurable x P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P)
    {q : ℕ → L} {r : ℕ → R} (hq : DenseRange q) (hr : DenseRange r)
    {v : L → ℝ≥0} {w : R → ℝ≥0} (hv : Continuous v) (hw : Continuous w)
    {a : L → ℝ} {b : R → ℝ} (ha : Continuous a) (hb : Continuous b)
    (s δ : ℝ≥0) (lv : ∀ i, v (q i) ≤ s) (lw : ∀ i, w (r i) ≤ s) (d : ℝ) :
    let cell := {ω | (∀ u, 0 < x ω+a u+W (v u) ω) ∧ ¬(∀ u, 0 < x ω+b u+W (w u) ω)}
    P.real {ω | ω ∈ cell ∧ x ω+d+W (s+δ) ω ≤ 0} =
      ∫ ω in cell, (gaussianReal 0 δ).real (Iic (-x ω-d-W s ω)) ∂P := by
  have cell_meas := (nullMeasurable_survival hx hW hq hv ha).inter (nullMeasurable_survival hx hW hr hw hb).compl
  have tail : Measurable (fun t : ℝ => gaussianReal 0 δ (Iic t)) :=
    measurable_measure_prodMk_left (ν:=gaussianReal 0 δ) (measurableSet_le measurable_snd measurable_fst)
  exact real_cell_integral cell_meas (tail.comp_aemeasurable ((hx.neg.sub_const d).sub (hW.aemeasurable s)))
    (fun _ => measure_lt_top _ _) (first_hit_cell_tail hx hW hind hq hr hv hw ha hb s δ lv lw d)

end SurvivalDiffusion
end

section
open Set Filter
open scoped Topology

namespace SurvivalDiffusion

/-- On a compact time interval, the first failure of strict survival is a zero
and every earlier nonnegative time has a positive position. -/
theorem first_zero {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f) (h0 : 0 < f 0)
    (hit : ∃ t ∈ Icc 0 T, f t ≤ 0) :
    ∃ τ ∈ Ioc 0 T, f τ = 0 ∧ ∀ t, 0 ≤ t → t < τ → 0 < f t := by
  let A := Icc 0 T ∩ f ⁻¹' Iic 0
  have cmp : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  have ne : A.Nonempty := by
    obtain ⟨t, ht, h⟩ := hit
    exact ⟨t, ht, h⟩
  obtain ⟨τ, hτ, least⟩ := cmp.exists_isMinOn ne (f := id) continuous_id.continuousOn
  have nonneg : 0 ≤ τ := hτ.1.1
  have strict : 0 < τ := lt_of_le_of_ne nonneg (by rintro rfl; exact (not_le_of_gt h0) hτ.2)
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' nonneg hf.continuousOn
    (show (0:ℝ) ∈ Icc (f τ) (f 0) from ⟨hτ.2,h0.le⟩)
  have early : τ ≤ r := least (show r ∈ A from ⟨⟨hr.1, hr.2.trans hτ.1.2⟩, hz.le⟩)
  have eq := le_antisymm early hr.2
  refine ⟨τ, ⟨strict,hτ.1.2⟩, eq ▸ hz, ?_⟩
  intro t ht hlt
  by_contra! h
  exact hlt.not_ge (least (show t ∈ A from ⟨⟨ht,hlt.le.trans hτ.1.2⟩,h⟩))

/-- Right endpoint of the mesh cell containing s, truncated at the terminal time. -/
noncomputable def gridRight (T s : ℝ) (n : ℕ) : ℝ :=
  let step := T / (n+1)
  min T ((⌈s/step⌉:ℤ) * step)

theorem gridRight_bounds {T s : ℝ} (hT : 0 < T) (hs : s ≤ T) (n : ℕ) :
    s ≤ gridRight T s n ∧ gridRight T s n ≤ s + T / (n+1) := by
  let step := T / ((n:ℝ)+1)
  have pos : 0 < step := by dsimp [step]; positivity
  have lo : s ≤ (⌈s/step⌉:ℝ)*step := (div_le_iff₀ pos).mp (Int.le_ceil _)
  have hi := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (s/step)) pos
  have hi' : (⌈s/step⌉:ℝ)*step ≤ s+step := by
    rw [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at hi
    exact hi.le
  exact ⟨le_min hs lo, (min_le_right _ _).trans hi'⟩

theorem gridRight_tendsto {T s : ℝ} (hT : 0 < T) (hs : s ≤ T) :
    Tendsto (gridRight T s) atTop (𝓝 s) := by
  have step : Tendsto (fun n : ℕ => T/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have upper : Tendsto (fun n : ℕ => s+T/((n:ℝ)+1)) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add step
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun n => (gridRight_bounds hT hs n).1) (fun n => (gridRight_bounds hT hs n).2)

theorem sampled_position_at_hit {T τ : ℝ} (hT : 0 < T) (ht : τ ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousAt f τ) (hit : f τ = 0) :
    Tendsto (fun n => f (gridRight T τ n)) atTop (𝓝 0) := by
  rw [← hit]
  exact hf.tendsto.comp (gridRight_tendsto hT ht)

/-- T+1 denotes survival for the whole window, separating survival from a hit exactly at T. -/
noncomputable def firstOnWindow (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  sInf (insert (T+1) (Icc 0 T ∩ f ⁻¹' Iic 0))

private theorem firstOnWindow_least {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    IsLeast (insert (T+1) (Icc 0 T ∩ f ⁻¹' Iic 0)) (firstOnWindow f T) := by
  let K := insert (T+1) (Icc 0 T ∩ f ⁻¹' Iic 0)
  have hc : IsCompact K := (isCompact_Icc.inter_right (isClosed_Iic.preimage hf)).insert _
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn (insert_nonempty _ _) (f := id) continuous_id.continuousOn
  have least : IsLeast K a := ⟨ha, fun _ hx => hmin hx⟩
  change IsLeast K (sInf K)
  rwa [least.csInf_eq]

theorem firstOnWindow_le_iff {f : ℝ → ℝ} (hf : Continuous f) {T t : ℝ} (ht : t ≤ T) :
    firstOnWindow f T ≤ t ↔ ∃ u ∈ Icc 0 t, f u ≤ 0 := by
  have least := firstOnWindow_least hf T
  constructor
  · intro h
    rcases least.1 with hT | hu
    · linarith
    · exact ⟨_, ⟨hu.1.1,h⟩, hu.2⟩
  · rintro ⟨u,hu,hit⟩
    exact (least.2 (mem_insert_of_mem _ ⟨⟨hu.1,hu.2.trans ht⟩,hit⟩)).trans hu.2

theorem firstOnWindow_eq_zero {f : ℝ → ℝ} (hf : Continuous f) (start : 0 < f 0)
    {T t : ℝ} (ht : t ≤ T) (hit : firstOnWindow f T = t) : f t = 0 := by
  obtain ⟨u, hu, hfu⟩ := (firstOnWindow_le_iff hf ht).mp hit.le
  obtain ⟨z, hz, zero, _⟩ := first_zero hf start ⟨u, hu, hfu⟩
  have hz' : firstOnWindow f T ≤ z := (firstOnWindow_le_iff hf (hz.2.trans ht)).mpr
    ⟨z, ⟨hz.1.le, le_rfl⟩, zero.le⟩
  have eq : t = z := le_antisymm (hit ▸ hz') hz.2
  exact eq ▸ zero

open MeasureTheory in
theorem hitting_time_no_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ → ℝ} (cont : ∀ᵐ ω ∂P, Continuous (f ω)) (start : ∀ᵐ ω ∂P, 0 < f ω 0)
    {T t : ℝ} (ht : t ≤ T) (atomless : P {ω | f ω t = 0} = 0) :
    P {ω | firstOnWindow (f ω) T = t} = 0 := by
  apply le_antisymm _ (by positivity)
  rw [← atomless]
  apply measure_mono_ae
  filter_upwards [cont,start] with ω hc h0 hh
  exact firstOnWindow_eq_zero hc h0 ht hh

end SurvivalDiffusion
end

section
open MeasureTheory Set

namespace SurvivalDiffusion

/-- The compact-window hitting event is null measurable even if the original
process has continuous paths only almost everywhere. -/
theorem measurable_hit_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ → ℝ} (mf : ∀ t, AEMeasurable (fun ω => f ω t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (f ω)) (t : ℝ) :
    NullMeasurableSet {ω | ∃ u ∈ Icc 0 t, f ω u ≤ 0} P := by
  by_cases ht : 0 ≤ t
  · let T := ↥(Icc (0:ℝ) t)
    letI : Nonempty T := ⟨⟨0,left_mem_Icc.mpr ht⟩⟩
    obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq T
    let samples (ω : Ω) (k : ℕ) := f ω (q k).val
    have ms : AEMeasurable samples P := aemeasurable_pi_lambda _ fun k => mf _
    apply ((ms.nullMeasurable measurable_survival_samples).compl).congr
    filter_upwards [hc] with ω hω
    apply propext
    change (¬ ∃ n : ℕ, ∀ k : ℕ, (1:ℝ)/(n+1) ≤ f ω (q k).val) ↔ (∃ u ∈ Icc 0 t, f ω u ≤ 0)
    have eq := positive_iff_samples (f := fun u : T => f ω u.val) hq (hω.comp continuous_subtype_val)
    rw [←eq]
    push Not
    exact ⟨fun ⟨u,h⟩ => ⟨u,u.property,h⟩,fun ⟨u,hu,h⟩ => ⟨⟨u,hu⟩,h⟩⟩
  · simp [Set.Icc_eq_empty ht]

theorem firstOnWindow_survival {f : ℝ → ℝ} {T : ℝ} (h : ¬∃ u ∈ Icc 0 T, f u ≤ 0) :
    firstOnWindow f T = T+1 := by
  have empty : Icc 0 T ∩ f ⁻¹' Iic 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu,hh⟩
    exact h ⟨u,hu,hh⟩
  simp [firstOnWindow,empty]

/-- A measurable representative may therefore be used in the mesh integrals. -/
theorem aemeasurable_firstOnWindow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ → ℝ} (mf : ∀ t, AEMeasurable (fun ω => f ω t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (f ω)) (T : ℝ) :
    AEMeasurable (fun ω => firstOnWindow (f ω) T) P := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace Ω P) ℝ _ _ (fun ω => firstOnWindow (f ω) T)
  apply measurable_of_Iic
  intro t
  change NullMeasurableSet {ω | firstOnWindow (f ω) T ≤ t} P
  by_cases ht : t ≤ T
  · apply (measurable_hit_event mf hc t).congr
    filter_upwards [hc] with ω h
    exact propext (firstOnWindow_le_iff h ht).symm
  · by_cases large : T+1 ≤ t
    · apply (MeasurableSet.univ.nullMeasurableSet (μ:=P)).congr
      filter_upwards [hc] with ω h
      apply propext
      change True ↔ firstOnWindow (f ω) T ≤ t
      apply iff_of_true trivial
      by_cases existsHit : ∃ u ∈ Icc 0 T, f ω u ≤ 0
      · exact ((firstOnWindow_le_iff h le_rfl).mpr existsHit).trans (le_of_not_ge ht)
      · simpa [firstOnWindow_survival existsHit] using large
    · apply (measurable_hit_event mf hc T).congr
      filter_upwards [hc] with ω h
      apply propext
      change (∃ u ∈ Icc 0 T, f ω u ≤ 0) ↔ firstOnWindow (f ω) T ≤ t
      constructor
      · exact fun e => ((firstOnWindow_le_iff h le_rfl).mpr e).trans (le_of_not_ge ht)
      · intro le
        by_contra noHit
        exact large (firstOnWindow_survival noHit ▸ le)

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace SurvivalDiffusion

/-- Common standard-normal space for all variances, including zero. -/
private theorem scaled_tail (v : ℝ≥0) (x : ℝ) :
    (gaussianReal 0 v).real (Iic x) =
      ∫ z, {z : ℝ | (v.sqrt : ℝ)*z ≤ x}.indicator (fun _ => (1:ℝ)) z ∂gaussianReal 0 1 := by
  have mapped : (gaussianReal 0 1).map ((v.sqrt : ℝ)*·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Subtype.ext (by change (v.sqrt : ℝ)^2 = v; exact_mod_cast NNReal.sq_sqrt v)
  have measurable : MeasurableSet {z : ℝ | (v.sqrt:ℝ)*z ≤ x} :=
    measurableSet_le (measurable_const.mul measurable_id) measurable_const
  have mf : Measurable (fun z : ℝ => (v.sqrt : ℝ)*z) := measurable_const.mul measurable_id
  rw [← mapped, map_measureReal_apply mf measurableSet_Iic]
  exact (integral_indicator_one measurable).symm

/-- The probability remains measurable when both parameters are random. -/
theorem measurable_gaussian_tail {Ω : Type*} [MeasurableSpace Ω] {v : Ω → ℝ≥0} {x : Ω → ℝ}
    (hv : Measurable v) (hx : Measurable x) :
    Measurable (fun ω => (gaussianReal 0 (v ω)).real (Iic (x ω))) := by
  let E := {z : Ω × ℝ | (NNReal.sqrt (v z.1) : ℝ)*z.2 ≤ x z.1}
  have he : MeasurableSet E := measurableSet_le
    ((NNReal.continuous_coe.measurable.comp (NNReal.continuous_sqrt.measurable.comp
      (hv.comp measurable_fst))).mul measurable_snd) (hx.comp measurable_fst)
  simp_rw [scaled_tail]
  have h := (stronglyMeasurable_const (b := (1:ℝ))).indicator he
  exact (h.integral_prod_right' (ν := gaussianReal 0 1)).measurable

/-- Joint sequential continuity at every strictly positive terminal variance. -/
theorem gaussian_tail_limit {v : ℕ → ℝ≥0} {V : ℝ≥0} (positive : 0 < V)
    (hv : Tendsto v atTop (𝓝 V)) {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => (gaussianReal 0 (v n)).real (Iic (x n))) atTop
      (𝓝 ((gaussianReal 0 V).real (Iic a))) := by
  simp_rw [scaled_tail]
  let ν := gaussianReal 0 1
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have roots : Tendsto (fun n => ((v n).sqrt : ℝ)) atTop (𝓝 (V.sqrt : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp (NNReal.continuous_sqrt.tendsto _ |>.comp hv)
  have nz : (V.sqrt : ℝ) ≠ 0 := by exact_mod_cast (NNReal.sqrt_pos.mpr positive).ne'
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    exact stronglyMeasurable_const.aestronglyMeasurable.indicator
      (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro z
    by_cases h : (((v n).sqrt:ℝ)*z ≤ x n)
    · simp only [Set.indicator,Set.mem_ofPred_eq,if_pos h,norm_one,le_refl]
    · simp only [Set.indicator,Set.mem_ofPred_eq,if_neg h,norm_zero,zero_le_one]
  · have off : ∀ᵐ z ∂ν, z ≠ a/(V.sqrt:ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton (a/(V.sqrt:ℝ)))
    filter_upwards [off] with z hz
    have ne : (V.sqrt:ℝ)*z ≠ a := fun e => hz ((eq_div_iff nz).mpr (by simpa [mul_comm] using e))
    have left := roots.mul_const z
    rcases lt_or_gt_of_ne ne with lo | hi
    · have eventually := left.eventually_lt hx lo
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually] with n hn
      simp only [Set.indicator,Set.mem_ofPred_eq,if_pos lo.le,if_pos hn.le]
    · have eventually := hx.eventually_lt left hi
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually] with n hn
      simp only [Set.indicator,Set.mem_ofPred_eq,if_neg hi.not_ge,if_neg hn.not_ge]

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SurvivalDiffusion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def located (x : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (D : ℝ → ℝ) (V : ℝ → ℝ≥0)
    (ω : Ω) (t : ℝ) : ℝ := x ω+D t+W (V t) ω

def positiveUntil (f : Ω → ℝ → ℝ) (t : ℝ) : Set Ω := {ω | ∀ u ∈ Icc 0 t, 0 < f ω u}

def endpointKernel (x : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (D : ℝ → ℝ) (V : ℝ → ℝ≥0)
    (T t : ℝ) (ω : Ω) := (gaussianReal 0 (V T-V t)).real (Iic (-x ω-D T-W (V t) ω))

theorem located_cont {x : Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {D : ℝ → ℝ} (hD : Continuous D) {V : ℝ → ℝ≥0} (hV : Continuous V) :
    ∀ᵐ ω ∂P, Continuous (located x W D V ω) := by
  filter_upwards [hW.cont] with ω path
  exact (continuous_const.add hD).add (path.comp hV)

theorem located_meas {x : Ω → ℝ} (hx : AEMeasurable x P) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (D : ℝ → ℝ) (V : ℝ → ℝ≥0) (t : ℝ) : AEMeasurable (fun ω => located x W D V ω t) P :=
  (hx.add_const _).add (hW.aemeasurable _)

theorem positiveUntil_null {f : Ω → ℝ → ℝ} (mf : ∀ t, AEMeasurable (fun ω => f ω t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (f ω)) (t : ℝ) : NullMeasurableSet (positiveUntil f t) P := by
  apply (measurable_hit_event mf hc t).compl.congr
  apply ae_of_all
  intro ω
  apply propext
  change (¬∃ u ∈ Icc 0 t, f ω u ≤ 0) ↔ ∀ u ∈ Icc 0 t, 0 < f ω u
  push Not
  rfl

variable [IsProbabilityMeasure P]

theorem endpointKernel_integrable {x : Ω → ℝ} (hx : AEMeasurable x P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (D : ℝ → ℝ) (V : ℝ → ℝ≥0) (T t : ℝ) :
    Integrable (endpointKernel x W D V T t) P := by
  have m : Measurable (fun z : ℝ => (gaussianReal 0 (V T-V t)).real (Iic z)) :=
    measurable_gaussian_tail measurable_const measurable_id
  have ae_m := m.comp_aemeasurable ((hx.neg.sub_const (D T)).sub (hW.aemeasurable (V t)))
  apply Integrable.of_bound ae_m.aestronglyMeasurable 1
  apply ae_of_all
  intro ω
  change ‖(gaussianReal 0 (V T-V t)).real (Iic (-x ω-D T-W (V t) ω))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem nested_cell_identity {x : Ω → ℝ} (hx : AEMeasurable x P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P)
    {D : ℝ → ℝ} (hD : Continuous D) {V : ℝ → ℝ≥0} (hV : Continuous V) (mono : Monotone V)
    {l r T : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hrT : r ≤ T) :
    let f := located x W D V
    let cell := positiveUntil f l \ positiveUntil f r
    P.real (cell ∩ {ω | f ω T ≤ 0}) = ∫ ω in cell, endpointKernel x W D V T r ω ∂P := by
  let L := ↥(Icc 0 l)
  let R := ↥(Icc 0 r)
  letI : Nonempty L := ⟨⟨0,left_mem_Icc.mpr hl⟩⟩
  letI : Nonempty R := ⟨⟨0,left_mem_Icc.mpr (hl.trans hlr)⟩⟩
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq L
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq R
  have a := first_hit_cell_real hx hW hind hq hs
    (hV.comp (continuous_subtype_val (p:=fun t => t ∈ Icc 0 l)))
    (hV.comp (continuous_subtype_val (p:=fun t => t ∈ Icc 0 r)))
    (hD.comp continuous_subtype_val) (hD.comp continuous_subtype_val)
    (V r) (V T-V r) (fun i => mono ((q i).property.2.trans hlr))
    (fun i => mono (s i).property.2) (D T)
  simp only [L,R,Function.comp_apply,add_tsub_cancel_of_le (mono hrT),Subtype.forall] at a
  exact a

end SurvivalDiffusion
end

section
open Set Filter

namespace SurvivalDiffusion

/-- The j-th point of the uniform mesh on [0,T] with n+1 cells. -/
noncomputable def meshTime (T : ℝ) (n i : ℕ) : ℝ := (i:ℝ)*(T/((n:ℝ)+1))

private theorem mesh_end (T : ℝ) (n : ℕ) : meshTime T n (n+1) = T := by
  have ne : (n:ℝ)+1 ≠ 0 := by positivity
  simp [meshTime,Nat.cast_add,ne,div_eq_mul_inv,mul_left_comm]

private theorem mesh_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (meshTime T n) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (div_nonneg hT (by positivity))

/-- The cells are exhaustive, including observations exactly on a mesh point. -/
theorem exists_hit_cell {T s : ℝ} (hT : 0 < T) (hs : s ∈ Ioc 0 T) (n : ℕ) :
    ∃ i : Fin (n+1), s ∈ Ioc (meshTime T n i.val) (meshTime T n (i.val+1)) := by
  have union := (mesh_mono hT.le n).biUnion_Ico_Ioc_map_succ 0 (n+1)
  have mem : s ∈ Ioc (meshTime T n 0) (meshTime T n (n+1)) := by
    rw [mesh_end]
    simpa [meshTime] using hs
  rw [← union] at mem
  obtain ⟨i,hi,cell⟩ := Set.mem_iUnion₂.mp mem
  exact ⟨⟨i,hi.2⟩,cell⟩

/-- A first hit in a mesh cell is rounded to that cell's right endpoint. -/
theorem gridRight_on_hit_cell {T s : ℝ} (hT : 0 < T) {n : ℕ} (i : Fin (n+1))
    (cell : s ∈ Ioc (meshTime T n i.val) (meshTime T n (i.val+1))) :
    gridRight T s n = meshTime T n (i.val+1) := by
  let width := T/((n:ℝ)+1)
  have pos : 0 < width := by dsimp [width]; positivity
  have lo : (i.val:ℝ) < s/width := (lt_div_iff₀ pos).mpr cell.1
  have hi : s/width ≤ (i.val:ℝ)+1 := (div_le_iff₀ pos).mpr (by simpa [meshTime,width] using cell.2)
  have ceil : ⌈s/width⌉ = (i.val:ℤ)+1 := Int.ceil_eq_iff.mpr (by push_cast; simp [lo,hi])
  have bound : meshTime T n (i.val+1) ≤ T :=
    (mesh_mono hT.le n (by omega : i.val+1 ≤ n+1)).trans_eq (mesh_end T n)
  change min T ((⌈s/width⌉:ℝ)*width) = meshTime T n (i.val+1)
  rw [ceil]
  push_cast
  simpa [meshTime,width] using min_eq_right bound

/-- Reading survival at the two endpoints detects exactly the half-open interval
of first-hitting times. This also covers a path which merely touches zero. -/
theorem first_hit_cell_iff {f : ℝ → ℝ} (hc : Continuous f) {T l r : ℝ} (hl : l ≤ T) (hr : r ≤ T) :
    ((∀ u ∈ Icc 0 l, 0 < f u) ∧ ¬ (∀ u ∈ Icc 0 r, 0 < f u)) ↔
      firstOnWindow f T ∈ Ioc l r := by
  have surv (a : ℝ) (ha : a ≤ T) : (∀ u ∈ Icc 0 a, 0 < f u) ↔ a < firstOnWindow f T := by
    rw [← not_le, firstOnWindow_le_iff hc ha]
    push Not
    rfl
  rw [surv l hl,surv r hr,not_lt]
  rfl

end SurvivalDiffusion
end

section
open MeasureTheory Set

namespace SurvivalDiffusion

/-- The sum of the first-hitting kernels on the mesh is one integral over
hitting times in (0,T], evaluated at their rounded right endpoints. -/
theorem integral_hit_cells {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℝ} (hT : 0 < T) (n : ℕ) (τ : Ω → ℝ) (mt : Measurable τ) (g : ℝ → Ω → ℝ)
    (integ : ∀ i : Fin (n+1), IntegrableOn (g (meshTime T n (i.val+1)))
      (τ ⁻¹' Ioc (meshTime T n i.val) (meshTime T n (i.val+1))) P) :
    ∫ ω in τ ⁻¹' Ioc 0 T, g (gridRight T (τ ω) n) ω ∂P =
      ∑ i : Fin (n+1), ∫ ω in τ ⁻¹' Ioc (meshTime T n i.val) (meshTime T n (i.val+1)),
        g (meshTime T n (i.val+1)) ω ∂P := by
  let piece (i : Fin (n+1)) := τ ⁻¹' Ioc (meshTime T n i.val) (meshTime T n (i.val+1))
  have ms (i : Fin (n+1)) : MeasurableSet (piece i) := mt measurableSet_Ioc
  have mono : Monotone (meshTime T n) := by
    intro i j h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (div_nonneg hT.le (by positivity))
  have last : meshTime T n (n+1) = T := by
    have ne : (n:ℝ)+1 ≠ 0 := by positivity
    simp [meshTime,Nat.cast_add,ne,div_eq_mul_inv,mul_left_comm]
  have allCells : τ ⁻¹' Ioc 0 T = ⋃ i, piece i := by
    ext ω
    constructor
    · intro h
      obtain ⟨i,hi⟩ := exists_hit_cell hT h n
      exact Set.mem_iUnion.mpr ⟨i,hi⟩
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      have lower : 0 ≤ meshTime T n i.val := by dsimp [meshTime]; positivity
      exact ⟨lower.trans_lt hi.1,hi.2.trans ((mono (by omega : i.val+1 ≤ n+1)).trans_eq last)⟩
  have disjoint : Pairwise (Function.onFun Disjoint piece) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact hj.1.not_ge (hi.2.trans (mono (by omega : i.val+1 ≤ j.val)))
    · exact hi.1.not_ge (hj.2.trans (mono (by omega : j.val+1 ≤ i.val)))
  have same (i : Fin (n+1)) : (fun ω => g (gridRight T (τ ω) n) ω) =ᵐ[P.restrict (piece i)]
      g (meshTime T n (i.val+1)) := by
    apply (ae_restrict_iff' (ms i)).mpr
    exact ae_of_all _ (fun ω h => congrArg (fun t => g t ω) (gridRight_on_hit_cell hT i h))
  rw [allCells,integral_iUnion_fintype ms disjoint (fun i => (integ i).congr (same i).symm)]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (same i)

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SurvivalDiffusion

/-- The probability of ending at or below zero is exactly an integral of the
free Gaussian terminal tail at the rounded first hit, on every uniform mesh. -/
theorem terminal_mesh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ℝ} (hx : AEMeasurable x P) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hind : IndepFun x (fun ω t => W t ω) P) {D : ℝ → ℝ} (hD : Continuous D)
    {V : ℝ → ℝ≥0} (hV : Continuous V) (mono : Monotone V) {T : ℝ} (hT : 0 < T)
    (start : ∀ᵐ ω ∂P, 0 < located x W D V ω 0) (τ : Ω → ℝ) (mt : Measurable τ)
    (rep : (fun ω => firstOnWindow (located x W D V ω) T) =ᵐ[P] τ) (n : ℕ) :
    P.real {ω | located x W D V ω T ≤ 0} = ∫ ω in τ ⁻¹' Ioc 0 T,
      endpointKernel x W D V T (gridRight T (τ ω) n) ω ∂P := by
  let f := located x W D V
  let t := meshTime T n
  let A (i : ℕ) := positiveUntil f (t i)
  let E := {ω | f ω T ≤ 0}
  have t0 : t 0 = 0 := by simp [t,meshTime]
  have tN : t (n+1) = T := by
    have ne : (n:ℝ)+1 ≠ 0 := by positivity
    simp [t,meshTime,Nat.cast_add,ne,div_eq_mul_inv,mul_left_comm]
  have tmono : Monotone t := fun i j le => mul_le_mul_of_nonneg_right (by exact_mod_cast le) (div_nonneg hT.le (by positivity))
  have cont : ∀ᵐ ω ∂P, Continuous (f ω) := located_cont hW hD hV
  have meas (s) : AEMeasurable (fun ω => f ω s) P := located_meas hx hW D V s
  have decreasing : Antitone A := by
    intro i j ij ω hω u hu
    exact hω u ⟨hu.1,hu.2.trans (tmono ij)⟩
  have nA (i) : NullMeasurableSet (A i) P := positiveUntil_null meas cont _
  have nE : NullMeasurableSet E P := (meas T).nullMeasurable measurableSet_Iic
  have beginAlive : ∀ᵐ ω ∂P, ω ∈ A 0 := by
    filter_upwards [start] with ω alive
    change ∀ u ∈ Icc 0 (t 0), 0 < f ω u
    simpa [t0] using alive
  have endDead : ∀ᵐ ω ∂P, ω ∈ E → ω ∉ A (n+1) := by
    apply ae_of_all
    intro ω e alive
    exact not_lt_of_ge e (alive T ⟨hT.le,tN.ge⟩)
  have sumLaw := sum_first_hit_cells A decreasing nA E nE (n+1) beginAlive endDead
  have realSum : P.real E = ∑ i : Fin (n+1), P.real ((A i.val \ A (i.val+1)) ∩ E) := by
    simp only [measureReal_def,sumLaw,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have cellEq (i : Fin (n+1)) : A i.val \ A (i.val+1) =ᵐ[P] τ ⁻¹' Ioc (t i.val) (t (i.val+1)) := by
    filter_upwards [cont,rep] with ω h e
    apply propext
    change ((∀ u ∈ Icc 0 (t i.val), 0 < f ω u) ∧ ¬∀ u ∈ Icc 0 (t (i.val+1)), 0 < f ω u) ↔ τ ω ∈ Ioc (t i.val) (t (i.val+1))
    change firstOnWindow (f ω) T = τ ω at e
    rw [←e]
    exact first_hit_cell_iff h ((tmono (by omega : i.val ≤ n+1)).trans_eq tN)
      ((tmono (by omega : i.val+1 ≤ n+1)).trans_eq tN)
  let g := endpointKernel x W D V T
  have sumInt := integral_hit_cells P hT n τ mt g (fun i => (endpointKernel_integrable hx hW D V T _).integrableOn)
  calc
    P.real E = ∑ i : Fin (n+1), P.real ((A i.val \ A (i.val+1)) ∩ E) := realSum
    _ = ∑ i : Fin (n+1), ∫ ω in τ ⁻¹' Ioc (t i.val) (t (i.val+1)), g (t (i.val+1)) ω ∂P := by
      apply Finset.sum_congr rfl
      intro i _
      have lo : 0 ≤ t i.val := t0 ▸ tmono (Nat.zero_le i.val)
      have hi := (tmono (by omega : i.val+1 ≤ n+1)).trans_eq tN
      have law := nested_cell_identity hx hW hind hD hV mono lo (tmono (Nat.le_succ i.val)) hi
      exact law.trans (setIntegral_congr_set (cellEq i))
    _ = _ := sumInt.symm

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SurvivalDiffusion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {x : Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}

private theorem joint_endpoint {v : ℝ≥0} (hx : AEMeasurable x P)
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P) :
    HasLaw (fun ω => (x ω, W v ω)) ((P.map x).prod (gaussianReal 0 v)) P := by
  have indep : IndepFun x (W v) P :=
    hind.comp measurable_id (measurable_pi_apply v)
  exact indep.hasLaw_prod (show HasLaw x (P.map x) P from ⟨hx, rfl⟩) (hW.hasLaw_eval v)

theorem free_endpoint_atomless {v : ℝ≥0} (hv : v ≠ 0) (hx : AEMeasurable x P)
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P) (d z : ℝ) :
    P {ω | x ω + d + W v ω = z} = 0 := by
  let event := {p : ℝ × ℝ | p.1 + d + p.2 = z}
  have hm : MeasurableSet event := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have H := (joint_endpoint (v := v) hx hW hind).measure_eq (p := fun p => p ∈ event) hm
  refine H.trans (Measure.measure_prod_null_of_ae_null hm ?_)
  let _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  filter_upwards with a
  change gaussianReal 0 v (Prod.mk a ⁻¹' event) = 0
  have section_eq : Prod.mk a ⁻¹' event = {z - (a + d)} := by
    ext y
    change (a+d+y=z) ↔ y=z-(a+d)
    constructor <;> intro H <;> linarith
  rw [section_eq, measure_singleton]

theorem free_endpoint_nonpositive {v : ℝ≥0} (hx : AEMeasurable x P)
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P) (d : ℝ) :
    P {ω | x ω + d + W v ω ≤ 0} =
      ∫⁻ a, gaussianReal 0 v (Iic (-(a+d))) ∂(P.map x) := by
  let event := {p : ℝ × ℝ | p.1 + d + p.2 ≤ 0}
  have hm : MeasurableSet event := measurableSet_le (by fun_prop) measurable_const
  have H := (joint_endpoint (v := v) hx hW hind).measure_eq (p := fun p => p ∈ event) hm
  refine H.trans ?_
  change ((P.map x).prod (gaussianReal 0 v)) event = _
  rw [Measure.prod_apply hm]
  apply lintegral_congr
  intro a
  apply congrArg (gaussianReal 0 v)
  ext y
  change (a+d+y≤0) ↔ y ≤ -(a+d)
  constructor <;> intro H <;> linarith

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace SurvivalDiffusion

/-- The first-passage cell endpoint approaches the actual hit. Both the remaining
clock variance and the terminal threshold may change from cell to cell. -/
theorem tail_at_hit {T τ : ℝ} (hT : 0 < T) (ht : τ ≤ T) (V : ℝ → ℝ≥0)
    (vcont : ContinuousAt V τ) (positive : V τ < V T) (D f : ℝ → ℝ)
    (dcont : ContinuousAt D τ) (fcont : ContinuousAt f τ) (hit : f τ = 0) :
    Tendsto (fun n => (gaussianReal 0 (V T - V (gridRight T τ n))).real
      (Iic (-f (gridRight T τ n) - (D T - D (gridRight T τ n))))) atTop
      (𝓝 ((gaussianReal 0 (V T - V τ)).real (Iic (-(D T-D τ))))) := by
  have grid := gridRight_tendsto hT ht
  apply gaussian_tail_limit (tsub_pos_of_lt positive)
  · exact tendsto_const_nhds.sub (vcont.tendsto.comp grid)
  · have zero := sampled_position_at_hit hT ht fcont hit
    simpa using zero.neg.sub (tendsto_const_nhds.sub (dcont.tendsto.comp grid))

/-- Integrating over the hitting paths is justified even when their first-hitting
times, their thresholds, and their clock variances vary across the mesh. -/
theorem integral_tail_at_hit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : Set Ω) (hA : MeasurableSet A) (v : ℕ → Ω → ℝ≥0) (x : ℕ → Ω → ℝ)
    (V : Ω → ℝ≥0) (a : Ω → ℝ) (mv : ∀ n, Measurable (v n)) (mx : ∀ n, Measurable (x n))
    (paths : ∀ᵐ ω ∂P, ω ∈ A → 0 < V ω ∧ Tendsto (fun n => v n ω) atTop (𝓝 (V ω)) ∧
      Tendsto (fun n => x n ω) atTop (𝓝 (a ω))) :
    Tendsto (fun n => ∫ ω in A, (gaussianReal 0 (v n ω)).real (Iic (x n ω)) ∂P) atTop
      (𝓝 (∫ ω in A, (gaussianReal 0 (V ω)).real (Iic (a ω)) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (measurable_gaussian_tail (mv n) (mx n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  · rw [ae_restrict_iff' hA]
    filter_upwards [paths] with ω h hmem
    obtain ⟨pos,vt,xt⟩ := h hmem
    exact gaussian_tail_limit pos vt xt

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SurvivalDiffusion

theorem measurable_rounded_kernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℝ} (hT : 0 < T) (n : ℕ) {τ : Ω → ℝ} (mt : Measurable τ) {g : ℝ → Ω → ℝ}
    (mg : ∀ t, AEStronglyMeasurable (g t) P) :
    AEStronglyMeasurable (fun ω => g (gridRight T (τ ω) n) ω) (P.restrict (τ ⁻¹' Ioc 0 T)) := by
  let piece (i : Fin (n+1)) := τ ⁻¹' Ioc (meshTime T n i.val) (meshTime T n (i.val+1))
  have sub : τ ⁻¹' Ioc 0 T ⊆ ⋃ i, piece i := by
    intro ω h
    obtain ⟨i,hi⟩ := exists_hit_cell hT h n
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  apply AEStronglyMeasurable.mono_measure _ (Measure.restrict_mono sub le_rfl)
  apply AEStronglyMeasurable.iUnion
  intro i
  apply (mg (meshTime T n (i.val+1))).restrict.congr
  apply (ae_restrict_iff' (mt measurableSet_Ioc)).mpr
  exact ae_of_all _ (fun ω h => congrArg (fun t => g t ω) (gridRight_on_hit_cell hT i h).symm)

/-- The nonpositive free terminal probability equals the Gaussian first-passage
integral on the original probability space, including an independent random start. -/
theorem brownian_first_passage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ℝ} (hx : AEMeasurable x P) {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hind : IndepFun x (fun ω t => W t ω) P) {D : ℝ → ℝ} (hD : Continuous D)
    {V : ℝ → ℝ≥0} (hV : Continuous V) (mono : Monotone V) {T : ℝ} (hT : 0 < T)
    (strict : StrictMonoOn V (Icc 0 T)) (start : ∀ᵐ ω ∂P, 0 < located x W D V ω 0) :
    let f := located x W D V
    let hit := fun ω => firstOnWindow (f ω) T
    P.real {ω | f ω T ≤ 0} = ∫ ω in hit ⁻¹' Ioc 0 T,
      (gaussianReal 0 (V T-V (hit ω))).real (Iic (-(D T-D (hit ω)))) ∂P := by
  let f := located x W D V
  let hit := fun ω => firstOnWindow (f ω) T
  have cont : ∀ᵐ ω ∂P, Continuous (f ω) := located_cont hW hD hV
  have mh : AEMeasurable hit P := aemeasurable_firstOnWindow (located_meas hx hW D V) cont T
  let τ := mh.mk hit
  have mt : Measurable τ := mh.measurable_mk
  have rep : hit =ᵐ[P] τ := mh.ae_eq_mk
  let g := endpointKernel x W D V T
  let K (s : ℝ) := (gaussianReal 0 (V T-V s)).real (Iic (-(D T-D s)))
  let A := τ ⁻¹' Ioc 0 T
  have hA : MeasurableSet A := mt measurableSet_Ioc
  have posT : 0 < V T := (show (0:ℝ≥0) ≤ V 0 from bot_le).trans_lt (strict ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT)
  have atom : P {ω | f ω T = 0} = 0 := free_endpoint_atomless posT.ne' hx hW hind (D T) 0
  have nT : ∀ᵐ ω ∂P, hit ω ≠ T := by
    rw [ae_iff]
    simpa [hit] using hitting_time_no_atoms cont start (T:=T) le_rfl atom
  have dct : Tendsto (fun n => ∫ ω in A, g (gridRight T (τ ω) n) ω ∂P) atTop (𝓝 (∫ ω in A, K (τ ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => measurable_rounded_kernel P hT n mt (fun s => (endpointKernel_integrable hx hW D V T s).aestronglyMeasurable)
    · exact integrable_const _
    · intro n
      apply ae_of_all
      intro ω
      change ‖(gaussianReal 0 _).real (Iic _)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · apply (ae_restrict_iff' hA).mpr
      filter_upwards [cont,start,rep,nT] with ω path atZero hrep notT hmem
      change τ ω ∈ Ioc 0 T at hmem
      have before : τ ω < T := lt_of_le_of_ne hmem.2 (hrep ▸ notT)
      have zero : f ω (τ ω) = 0 := firstOnWindow_eq_zero path atZero hmem.2 hrep
      have lim := tail_at_hit hT hmem.2 V hV.continuousAt
        (strict ⟨hmem.1.le,hmem.2⟩ ⟨hT.le,le_rfl⟩ before) D (f ω) hD.continuousAt path.continuousAt zero
      have same (s : ℝ) : -f ω s-(D T-D s) = -x ω-D T-W (V s) ω := by unfold f located; ring
      simpa only [same,g,K,endpointKernel] using lim
  have fixed (n : ℕ) := terminal_mesh hx hW hind hD hV mono hT start τ mt rep n
  have eq : (fun n => ∫ ω in A, g (gridRight T (τ ω) n) ω ∂P) = fun _ : ℕ => P.real {ω | f ω T ≤ 0} :=
    funext fun n => (fixed n).symm
  rw [eq] at dct
  have sets : A =ᵐ[P] hit ⁻¹' Ioc 0 T := by
    filter_upwards [rep] with ω e
    exact propext (show τ ω ∈ Ioc 0 T ↔ hit ω ∈ Ioc 0 T by rw [e])
  calc
    P.real {ω | f ω T ≤ 0} = ∫ ω in A, K (τ ω) ∂P := tendsto_nhds_unique tendsto_const_nhds dct
    _ = ∫ ω in hit ⁻¹' Ioc 0 T, K (τ ω) ∂P := setIntegral_congr_set sets
    _ = ∫ ω in hit ⁻¹' Ioc 0 T, K (hit ω) ∂P := integral_congr_ae (ae_restrict_of_ae (rep.symm.fun_comp K))

end SurvivalDiffusion
end

section
open MeasureTheory Set

namespace SurvivalDiffusion

/-- Exchange the derivative integrated after a random hitting time with the
probability that a hit occurred no later than its integration variable. -/
theorem first_hit_fubini {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure ℝ) [SFinite ν] (τ : Ω → ℝ) (mt : Measurable τ) {g : ℝ → ℝ} (hg : Integrable g ν) :
    ∫ ω, ∫ s in Ici (τ ω), g s ∂ν ∂P = ∫ s, P.real {ω | τ ω ≤ s} * g s ∂ν := by
  let E := {z : Ω × ℝ | τ z.1 ≤ z.2}
  have he : MeasurableSet E := measurableSet_le (mt.comp measurable_fst) measurable_snd
  let f (ω : Ω) (s : ℝ) := E.indicator (fun z => g z.2) (ω,s)
  have integrable : Integrable (Function.uncurry f) (P.prod ν) := (hg.comp_snd P).indicator he
  have left (ω) : (∫ s, f ω s ∂ν) = ∫ s in Ici (τ ω), g s ∂ν := by
    rw [←integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by by_cases h : τ ω ≤ s <;> simp [f,E,h,Set.indicator,Set.mem_Ici])
  have right (s) : (∫ ω, f ω s ∂P) = P.real {ω | τ ω ≤ s} * g s := by
    have ms : MeasurableSet {ω | τ ω ≤ s} := measurableSet_le mt measurable_const
    rw [←smul_eq_mul,←integral_indicator_const (g s) ms]
    apply integral_congr_ae
    exact ae_of_all _ (fun ω => by by_cases h : τ ω ≤ s <;> simp [f,E,h,Set.indicator])
  calc
    (∫ ω, ∫ s in Ici (τ ω), g s ∂ν ∂P) = ∫ ω, ∫ s, f ω s ∂ν ∂P := by simp_rw [left]
    _ = ∫ s, ∫ ω, f ω s ∂P ∂ν := integral_integral_swap integrable
    _ = _ := by simp_rw [right]

/-- Integration by parts needs only an integrable kernel derivative and a
terminal value; it allows the hitting distribution to be singular. -/
theorem first_hit_parts {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure ℝ) [SFinite ν] (τ : Ω → ℝ) (mt : Measurable τ) {g : ℝ → ℝ} (hg : Integrable g ν)
    {K : Ω → ℝ} {c : ℝ} (repr : ∀ᵐ ω ∂P, K ω = c-∫ s in Ici (τ ω), g s ∂ν) :
    (∫ ω, K ω ∂P) = P.real univ*c - ∫ s, P.real {ω | τ ω ≤ s} * g s ∂ν := by
  let E := {z : Ω × ℝ | τ z.1 ≤ z.2}
  have he : MeasurableSet E := measurableSet_le (mt.comp measurable_fst) measurable_snd
  have ig := ((hg.comp_snd P).indicator he).integral_prod_left
  have ranges : Integrable (fun ω => ∫ s in Ici (τ ω), g s ∂ν) P := by
    apply ig.congr
    apply ae_of_all
    intro ω
    change (∫ s, E.indicator (fun z => g z.2) (ω,s) ∂ν) = ∫ s in Ici (τ ω), g s ∂ν
    rw [←integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by by_cases h : τ ω ≤ s <;> simp [E,h,Set.indicator,Set.mem_Ici])
  rw [integral_congr_ae repr,integral_sub (integrable_const c) ranges,integral_const,smul_eq_mul,
    first_hit_fubini P ν τ mt hg]

end SurvivalDiffusion
end

section
open MeasureTheory Set
open scoped ENNReal

namespace SurvivalDiffusion

/-- The measured first-hit distribution on [0,T] is one minus survival,
including at t=0. Only a.e. continuity of the paths is required. -/
theorem hit_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ → ℝ} (mf : ∀ t, AEMeasurable (fun ω => f ω t) P)
    (cont : ∀ᵐ ω ∂P, Continuous (f ω)) (start : ∀ᵐ ω ∂P, 0 < f ω 0)
    {T s : ℝ} (hT : 0 ≤ T) (hs : s ≤ T) {τ : Ω → ℝ} (mt : Measurable τ)
    (rep : (fun ω => firstOnWindow (f ω) T) =ᵐ[P] τ) :
    (P.restrict (τ ⁻¹' Ioc 0 T)).real {ω | τ ω ≤ s} = 1-P.real (positiveUntil f s) := by
  have event : MeasurableSet {ω | τ ω ≤ s} := measurableSet_le mt measurable_const
  rw [measureReal_restrict_apply event,←probReal_univ (μ:=P),←measureReal_compl₀ (positiveUntil_null mf cont s)]
  apply measureReal_congr
  filter_upwards [cont,start,rep] with ω path atZero h
  change firstOnWindow (f ω) T = τ ω at h
  have pos : 0 < τ ω := by
    rw [←h,lt_iff_not_ge,firstOnWindow_le_iff path hT]
    simpa using atZero
  apply propext
  change (τ ω ≤ s ∧ τ ω ∈ Ioc 0 T) ↔ ¬ (∀ u ∈ Icc 0 s, 0 < f ω u)
  have survive : firstOnWindow (f ω) T ≤ s ↔ ¬ (∀ u ∈ Icc 0 s, 0 < f ω u) := by
    rw [firstOnWindow_le_iff path hs]
    push Not
    rfl
  rw [h] at survive
  exact ⟨fun H => survive.mp H.1,fun H => ⟨survive.mpr H,pos,(survive.mpr H).trans hs⟩⟩

/-- If the hitting kernel has an integrable time derivative and terminal value
c, the first-passage equation has its usual integration-by-parts form. -/
theorem kernel_law_parts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ → ℝ} (mf : ∀ t, AEMeasurable (fun ω => f ω t) P)
    (cont : ∀ᵐ ω ∂P, Continuous (f ω)) (start : ∀ᵐ ω ∂P, 0 < f ω 0)
    {T : ℝ} (hT : 0 < T) {τ : Ω → ℝ} (mt : Measurable τ)
    (rep : (fun ω => firstOnWindow (f ω) T) =ᵐ[P] τ) {K k : ℝ → ℝ} {c : ℝ}
    (ig : IntegrableOn k (Ioc 0 T)) (noAtom : ∀ᵐ ω ∂P, τ ω ≠ T)
    (primitive : ∀ s ∈ Ioo 0 T, K s = c-∫ u in s..T, k u) :
    c * (1-P.real (positiveUntil f T)) = (∫ ω in τ ⁻¹' Ioc 0 T, K (τ ω) ∂P) +
      ∫ s in Ioc 0 T, (1-P.real (positiveUntil f s))*k s := by
  let A := τ ⁻¹' Ioc 0 T
  let Q := P.restrict A
  let ν := volume.restrict (Ioc (0:ℝ) T)
  have mA : MeasurableSet A := mt measurableSet_Ioc
  have eq : ∀ᵐ ω ∂Q, K (τ ω) = c - ∫ s in Ici (τ ω), k s ∂ν := by
    apply (ae_restrict_iff' mA).mpr
    filter_upwards [noAtom] with ω ne ha
    change τ ω ∈ Ioc 0 T at ha
    rw [primitive _ ⟨ha.1,lt_of_le_of_ne ha.2 ne⟩,intervalIntegral.integral_of_le ha.2]
    have inter : Ici (τ ω) ∩ Ioc 0 T = Icc (τ ω) T := by ext t; simp; grind
    change _ = c-∫ s, k s ∂(volume.restrict (Ioc 0 T)).restrict (Ici (τ ω))
    rw [Measure.restrict_restrict measurableSet_Ici,inter,integral_Icc_eq_integral_Ioc]
  have parts := first_hit_parts Q ν τ mt ig eq
  have massQ : Q.real univ = 1-P.real (positiveUntil f T) := by
    rw [←hit_cdf mf cont start hT.le le_rfl mt rep]
    change (P.restrict A).real univ = (P.restrict A).real {ω | τ ω ≤ T}
    rw [measureReal_restrict_apply MeasurableSet.univ,measureReal_restrict_apply (measurableSet_le mt measurable_const),univ_inter]
    congr 1
    exact (inter_eq_right.mpr (fun ω (hω : τ ω ∈ Ioc 0 T) => hω.2)).symm
  have weighted : (∫ s, Q.real {ω | τ ω ≤ s}*k s ∂ν) = ∫ s in Ioc 0 T, (1-P.real (positiveUntil f s))*k s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact congrArg (· * k s) (hit_cdf mf cont start hT.le hs.2 mt rep)
  rw [weighted,massQ] at parts
  change c * (1-P.real (positiveUntil f T)) = (∫ ω, K (τ ω) ∂Q) + _
  linarith

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal Interval

namespace SurvivalDiffusion

def brownClock (q : ℝ → ℝ) (s : ℝ) := (primitive q s).toNNReal

/-- The Brownian survival probability satisfies the integrated-by-parts
Volterra equation with the actual measurable drift, clock rate and initial law. -/
theorem brownian_volterra {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ℝ} (hx : AEMeasurable x P) (posX : ∀ᵐ ω ∂P, 0 < x ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P)
    {b q : ℝ → ℝ} (mb : Measurable b) (mq : Measurable q) {B : ℝ≥0}
    (bd : ∀ s, |b s| ≤ B) (rng : ∀ s, q s ∈ Icc (1/4:ℝ) 1) {T : ℝ} (hT : 0 < T) :
    let f := located x W (primitive b) (brownClock q)
    (1-P.real (positiveUntil f T))/2 =
      initialMix (P.map x) (primitive b T) (primitive q T) +
      ∫ s in (0:ℝ)..T, (1-P.real (positiveUntil f s))*clockSlope b q T s := by
  let V := brownClock q
  let f := located x W (primitive b) V
  have qbound (s : ℝ) : |q s| ≤ (1:ℝ≥0) := by rw [abs_of_nonneg (by linarith [(rng s).1])]; exact (rng s).2
  have hD := (primitive_lip mb bd).continuous
  have hV : Continuous V := continuous_real_toNNReal.comp (primitive_lip mq qbound).continuous
  have hm : Monotone (primitive q) := fun s t h => by linarith [(primitive_rate_range mq rng h).1]
  have mono : Monotone V := Real.toNNReal_monotone.comp hm
  have value {s : ℝ} (hs : 0 ≤ s) : (V s : ℝ) = primitive q s := by
    apply Real.coe_toNNReal
    simpa [primitive] using hm hs
  have strict : StrictMonoOn V (Icc 0 T) := by
    intro s hs t ht st
    rw [←NNReal.coe_lt_coe,value hs.1,value ht.1]
    linarith [(primitive_rate_range mq rng st.le).1]
  have v0 : V 0 = 0 := by simp [V,brownClock,primitive]
  have vT : 0 < V T := v0 ▸ strict (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  have start : ∀ᵐ ω ∂P, 0 < f ω 0 := by
    filter_upwards [posX,hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hx0 hw0
    simpa [f,located,v0,primitive,hw0] using hx0
  have cont := located_cont (x:=x) hW hD hV
  have mf := located_meas hx hW (primitive b) V
  let hit := fun ω => firstOnWindow (f ω) T
  have mh : AEMeasurable hit P := aemeasurable_firstOnWindow mf cont T
  let τ := mh.mk hit
  have mt : Measurable τ := mh.measurable_mk
  have eq : hit =ᵐ[P] τ := mh.ae_eq_mk
  have noHit : ∀ᵐ ω ∂P, hit ω ≠ T := by
    rw [ae_iff]
    simpa [hit] using hitting_time_no_atoms cont start (T:=T) le_rfl (free_endpoint_atomless vT.ne' hx hW hind (primitive b T) 0)
  have noAtom : ∀ᵐ ω ∂P, τ ω ≠ T := by filter_upwards [eq,noHit] with ω e n; exact e ▸ n
  obtain ⟨intK,primK⟩ := clock_primitive mb mq bd rng hT
  have parts := kernel_law_parts mf cont start hT mt eq
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp intK) noAtom primK
  let H (s : ℝ) := (gaussianReal 0 (V T-V s)).real (Iic (-(primitive b T-primitive b s)))
  have standard {s : ℝ} (hs : s ∈ Ioo 0 T) : H s = clockKernel b q T s := by
    have lt := strict ⟨hs.1.le,hs.2.le⟩ (right_mem_Icc.mpr hT.le) hs.2
    dsimp only [H]
    rw [normal_tail_scaled _ (tsub_pos_of_lt lt),NNReal.coe_sub lt.le,value hT.le,value hs.1.le]
    rfl
  have sets : τ ⁻¹' Ioc 0 T =ᵐ[P] hit ⁻¹' Ioc 0 T := by
    filter_upwards [eq] with ω h
    exact propext (show τ ω ∈ Ioc 0 T ↔ hit ω ∈ Ioc 0 T by rw [h])
  have paid : (∫ ω in τ ⁻¹' Ioc 0 T, clockKernel b q T (τ ω) ∂P) = P.real {ω | f ω T ≤ 0} := by
    rw [brownian_first_passage hx hW hind hD hV mono hT strict start,←setIntegral_congr_set sets]
    apply integral_congr_ae
    apply (ae_restrict_iff' (mt measurableSet_Ioc)).mpr
    filter_upwards [eq,noAtom] with ω h n hh
    change τ ω ∈ Ioc 0 T at hh
    change clockKernel b q T (τ ω) = H (hit ω)
    rw [h,standard ⟨hh.1,lt_of_le_of_ne hh.2 n⟩]
  have free : P.real {ω | f ω T ≤ 0} = initialMix (P.map x) (primitive b T) (primitive q T) := by
    let d := primitive b T
    let g (a : ℝ) := gaussianReal 0 (V T) (Iic (-(a+d)))
    have tail : Measurable (fun t : ℝ => gaussianReal 0 (V T) (Iic t)) :=
      measurable_measure_prodMk_left (ν:=gaussianReal 0 (V T)) (measurableSet_le measurable_snd measurable_fst)
    have mg : Measurable g := tail.comp (by fun_prop)
    have law : P {ω | f ω T ≤ 0} = ∫⁻ a, g a ∂(P.map x) := free_endpoint_nonpositive hx hW hind d
    rw [measureReal_def,law,←integral_toReal mg.aemeasurable (ae_of_all _ (fun a => measure_lt_top _ _))]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    change (gaussianReal 0 (V T)).real (Iic (-(a+d))) = initialKernel (a+d) (primitive q T)
    rw [normal_tail_scaled _ vT,value hT.le]
    rfl
  rw [paid,free] at parts
  dsimp only
  rw [intervalIntegral.integral_of_le hT.le]
  simpa only [div_eq_inv_mul,mul_one,V] using parts

end SurvivalDiffusion
end

section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Interval

namespace SurvivalDiffusion

open OMA.S_mo_421291

private def extended (b : ℝ → ℝ) (s : ℝ) := b (max 0 s)
private def hitLaw (m : ℝ≥0 → ℝ) (s : ℝ) := 1-m s.toNNReal

private theorem extended_primitive (b : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    primitive (extended b) t = ∫ s in (0:ℝ)..t, b s := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp [extended,max_eq_right hs.1]

private theorem extended_clock (b : ℝ → ℝ) (m : ℝ≥0 → ℝ) (t : ℝ≥0) :
    brownClock (rate (extended b) (hitLaw m)) t = clock b m t := by
  unfold brownClock primitive clock
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.coe_nonneg] at hs
  by_cases h : 0 < b s <;> simp [extended,max_eq_right hs.1,rate,noise,hitLaw,h,inv_pow]

private theorem matching_alive {Ω : Type*} (b : ℝ → ℝ) (m : ℝ≥0 → ℝ) (x : Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    positiveUntil (located x W (primitive (extended b)) (brownClock (rate (extended b) (hitLaw m)))) t =
      alive b m x W t.toNNReal := by
  have pos (s : ℝ≥0) (ω : Ω) : located x W (primitive (extended b)) (brownClock (rate (extended b) (hitLaw m))) ω s =
      position b m x W s ω := by rw [located,position,extended_clock,extended_primitive b s.coe_nonneg]
  ext ω
  constructor
  · intro survive s h
    rw [←pos]
    exact survive s ⟨s.coe_nonneg,by simpa [Real.coe_toNNReal _ ht] using (show (s:ℝ) ≤ (t.toNNReal:ℝ) from h)⟩
  · intro survive s hs
    have order : s.toNNReal ≤ t.toNNReal := Real.toNNReal_monotone hs.2
    have value := survive s.toNNReal order
    rwa [←pos,Real.coe_toNNReal _ hs.1] at value

private theorem survival_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ℝ} (hx : AEMeasurable x P) (posX : ∀ᵐ ω ∂P, 0 < x ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hind : IndepFun x (fun ω t => W t ω) P)
    {b : ℝ → ℝ} (mb : Measurable b) {B : ℝ≥0} (bd : ∀ s, |extended b s| ≤ B)
    {m : ℝ≥0 → ℝ} (hm : IsSurvival P b m x W) :
    VolterraSolution (P.map x) (extended b) (hitLaw m) := by
  let F := hitLaw m
  let q := rate (extended b) F
  let f := located x W (primitive (extended b)) (brownClock q)
  have mb' : Measurable (extended b) := mb.comp (measurable_const.max measurable_id)
  have mF : Measurable F := measurable_const.sub (hm.1.comp measurable_real_toNNReal)
  have rng (s : ℝ) : F s ∈ Icc (0:ℝ) 1 := by
    change 1-m s.toNNReal ∈ Icc (0:ℝ) 1
    constructor <;> linarith [(hm.2.1 s.toNNReal).1,(hm.2.1 s.toNNReal).2]
  have Fval {s : ℝ} (hs : 0 ≤ s) : 1-P.real (positiveUntil f s) = F s := by
    rw [show positiveUntil f s = alive b m x W s.toNNReal from matching_alive b m x W hs,measureReal_def,←hm.2.2]
    rfl
  refine ⟨mF,rng,?_,?_⟩
  · change F 0 = 0
    rw [←Fval le_rfl]
    have univ : positiveUntil f 0 =ᵐ[P] univ := by
      filter_upwards [posX,hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hi hw
      apply propext
      change (∀ s ∈ Icc (0:ℝ) 0, 0 < f ω s) ↔ True
      simp [f,located,brownClock,primitive,hw,hi]
    rw [measureReal_congr univ,probReal_univ,sub_self]
  · intro t ht
    have law := brownian_volterra hx posX hW hind mb' (rate_meas mb' mF) bd (rate_range rng) ht
    change (1-P.real (positiveUntil f t))/2 = initialMix (P.map x) (primitive (extended b) t) (primitive q t) +
      (∫ s in (0:ℝ)..t, (1-P.real (positiveUntil f s))*clockSlope (extended b) q t s) at law
    rw [Fval ht.le] at law
    have integral : (∫ s in (0:ℝ)..t, (1-P.real (positiveUntil f s))*clockSlope (extended b) q t s) =
        ∫ s in (0:ℝ)..t, F s*clockSlope (extended b) q t s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.le] at hs
      exact congrArg (·*clockSlope (extended b) q t s) (Fval hs.1)
    exact law.trans (congrArg (_+·) integral)

/-- Uniqueness for the exact stated Brownian-clock problem and its stopped
paths, for an arbitrary bounded measurable drift and independent positive start. -/
theorem complete_solution : type_of% @OMA.S_mo_421291.main := by
  intro Ω _ P _ x W b m₁ m₂ hx hp hW hi mb hB h₁ h₂
  obtain ⟨C,hC⟩ := hB
  have hc : 0 ≤ C := (abs_nonneg (b 0)).trans (hC 0 le_rfl)
  let B : ℝ≥0 := ⟨C,hc⟩
  have bd (s : ℝ) : |extended b s| ≤ B := hC _ (le_max_left 0 s)
  have mx := hx.aestronglyMeasurable.aemeasurable
  letI : IsProbabilityMeasure (P.map x) := P.isProbabilityMeasure_map mx
  have pos : ∀ᵐ y ∂(P.map x), 0 < y := (ae_map_iff mx measurableSet_Ioi).mpr hp
  have all := volterra_unique pos (mb.comp (measurable_const.max measurable_id)) bd
    (survival_law mx hp hW hi mb bd h₁) (survival_law mx hp hW hi mb bd h₂)
  have equal : m₁ = m₂ := by
    funext t
    have hh := all t t.coe_nonneg
    simpa [hitLaw] using hh
  subst m₂
  exact ⟨rfl,ae_of_all _ (fun ω t => rfl)⟩

end SurvivalDiffusion
end

theorem OMA.solution : type_of% @OMA.S_mo_421291.main := SurvivalDiffusion.complete_solution

end
