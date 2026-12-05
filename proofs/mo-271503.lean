import OMAStatements.S_mo_271503
import Mathlib

/-!
Hans posed MathOverflow question 271503. The median bound for convex Gaussian
functions is due to Stanisław Kwapień (1994). The argument through Ehrhard’s
inequality is described by Gozlan, Madiman, Roberto and Samson. The q11
semigroup comparison used here follows the method of Barthe and Huet.
-/

open Real

namespace N

/-- Translation of the one-dimensional normal density with variance t. -/
noncomputable def q1 (t r w : ℝ) : ℝ :=
  (sqrt (2*π))⁻¹ * (sqrt t)⁻¹ * exp (-((w-r)^2)/(2*t))

theorem q2 (t r w : ℝ) :
    HasDerivAt (fun u => q1 t u w) (q1 t r w * ((w-r)/t)) r := by
  have h := (((((hasDerivAt_id r).const_sub w).pow 2).neg.div_const (2*t)).exp).const_mul
    ((sqrt (2*π))⁻¹ * (sqrt t)⁻¹)
  apply h.congr_deriv
  simp only [q1, id_eq, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem q3 (t r w : ℝ) :
    HasDerivAt (deriv (fun u => q1 t u w))
      (q1 t r w * ((w-r)^2/t^2 - 1/t)) r := by
  rw [show deriv (fun u => q1 t u w) = fun u => q1 t u w * ((w-u)/t) by
    funext u; exact (q2 t u w).deriv]
  apply ((q2 t r w).mul (((hasDerivAt_id r).const_sub w).div_const t)).congr_deriv
  simp only [id_eq]
  ring

theorem q4 {t : ℝ} (ht : 0 < t) (r w : ℝ) :
    HasDerivAt (fun u => q1 u r w)
      (q1 t r w * ((w-r)^2/t^2 - 1/t) / 2) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
  have hden := (hasDerivAt_id t).const_mul (2 : ℝ)
  have hex := ((hasDerivAt_const t (-((w-r)^2))).div hden (by positivity)).exp
  apply ((hs.const_mul ((sqrt (2*π))⁻¹)).mul hex).congr_deriv
  simp only [id_eq, q1, Pi.div_apply, Pi.inv_apply]
  have hs0 := (Real.sqrt_pos.2 ht).ne'
  have hs2 := Real.sq_sqrt ht.le
  generalize hv : sqrt t = v at hs2 hs0 ⊢
  rw [← hs2]
  field_simp [hs0]
  ring

/-- Uniform spatial decay on a compact neighborhood in time and center. -/
theorem q5 {t₀ t t₁ r R : ℝ} (h₀ : 0 < t₀)
    (hl : t₀ ≤ t) (hr : t ≤ t₁) (hc : |r| ≤ R) (w : ℝ) :
    exp (-((w-r)^2)/(2*t)) ≤ exp (R^2/(2*t₀)) * exp (-(w^2)/(4*t₁)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htt := h₀.trans_le hl
  have hr2 : r^2 ≤ R^2 := by
    calc r^2 = |r|^2 := (sq_abs _).symm
         _ ≤ R^2 := pow_le_pow_left₀ (abs_nonneg _) hc _
  calc
    -((w-r)^2)/(2*t) ≤ (R^2 - w^2/2)/(2*t) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (w-2*r)]
    _ = R^2/(2*t) - w^2/(4*t) := by ring
    _ ≤ R^2/(2*t₀) - w^2/(4*t₁) := sub_le_sub
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
    _ = _ := by ring

theorem q6 {b : ℝ} (hb : 0 < b) (C : ℝ) :
    MeasureTheory.Integrable (fun w : ℝ => C * ((1+w^2) * exp (-b*w^2))) := by
  have h2 : MeasureTheory.Integrable (fun w : ℝ => w^2 * exp (-b*w^2)) := by
    simpa only [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1:ℝ) < 2)
  have h := ((integrable_exp_neg_mul_sq hb).add h2).const_mul C
  simpa only [Pi.add_apply, add_mul, one_mul] using h


open MeasureTheory Filter Set Topology

noncomputable def q7 (t r w : ℝ) := q1 t r w * ((w-r)/t)
noncomputable def q8 (t r w : ℝ) := q1 t r w * ((w-r)^2/t^2-1/t)

theorem q9 (t r w : ℝ) : HasDerivAt (fun u => q7 t u w) (q8 t r w) r := by
  convert q3 t r w using 1
  · exact funext fun u => (q2 t u w).deriv.symm
  · rfl

theorem q10 {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (_hR : 0 ≤ R) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ t r w, a ≤ t → t ≤ b → |r| ≤ R →
      |q1 t r w| ≤ B w ∧ |q7 t r w| ≤ B w ∧ |q8 t r w| ≤ B w := by
  let D := (sqrt (2*π))⁻¹ * (sqrt a)⁻¹ * exp (R^2/(2*a))
  let v := a⁻¹
  let P := 4 * (1+R^2) * (1+v^2+v)
  have hv : 0 ≤ v := inv_nonneg.mpr ha.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 1 ≤ P := by dsimp [P]; nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg v), mul_nonneg (sq_nonneg R) hv, sq_nonneg R, sq_nonneg v]
  have hb := ha.trans_le hab
  refine ⟨fun w => D*P*((1+w^2)*exp (-(1/(4*b))*w^2)), q6 (by positivity) _, ?_⟩
  intro t r w hat htb hrc
  have ht := ha.trans_le hat
  have hi : t⁻¹ ≤ v := inv_anti₀ ha hat
  have hr : r^2 ≤ R^2 := (sq_abs r).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hrc 2)
  have hv2 : (t⁻¹)^2 ≤ v^2 := pow_le_pow_left₀ (by positivity) hi _
  let E := exp (-(1/(4*b))*w^2)
  have hE : 0 ≤ E := (exp_pos _).le
  have hk : |q1 t r w| ≤ D * E := by
    rw [abs_of_nonneg (show 0 ≤ q1 t r w by unfold q1; positivity)]
    have h := q5 ha hat htb hrc w
    have h₁ := inv_anti₀ (sqrt_pos.2 ha) (sqrt_le_sqrt hat)
    dsimp [q1,D,E]
    rw [show -(1/(4*b))*w^2 = -(w^2)/(4*b) by ring]
    calc
      _ ≤ ((sqrt (2*π))⁻¹*(sqrt a)⁻¹) * (exp (R^2/(2*a)) * exp (-(w^2)/(4*b))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h (by positivity) (by positivity)
      _ = _ := by ring
  have hwr : (w-r)^2 ≤ 2*(1+R^2)*(1+w^2) := by
    nlinarith [sq_nonneg (w+r), sq_nonneg (R*w)]
  let A := 2*(1+R^2)*(1+w^2)
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg R, sq_nonneg w, sq_nonneg (R*w)]
  have hwra : |w-r| ≤ A := by nlinarith [sq_abs (w-r), sq_nonneg (|w-r|-1)]
  have hm : A * (1+v^2+v) ≤ P * (1+w^2) := by
    dsimp [A,P]
    have hh : 0 ≤ (1+R^2)*(1+w^2)*(1+v^2+v) := by positivity
    linarith only [show 2*((1+R^2)*(1+w^2)*(1+v^2+v)) ≤ 4*((1+R^2)*(1+w^2)*(1+v^2+v)) by linarith]
  have hbig : 1 ≤ P*(1+w^2) := by nlinarith [mul_nonneg (show 0 ≤ P by linarith) (sq_nonneg w)]
  have hlin : |(w-r)/t| ≤ P*(1+w^2) := by
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul hwra hi (by positivity) (by linarith)).trans
      ((mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg v] : v ≤ 1+v^2+v) (by linarith)).trans hm)
  have hquad : |(w-r)^2/t^2-1/t| ≤ P*(1+w^2) := by
    calc
      _ ≤ (w-r)^2 * (t⁻¹)^2 + t⁻¹ := by
        have h := abs_sub_le ((w-r)^2/t^2) 0 (1/t)
        rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (w-r)^2/t^2), abs_of_nonneg (by positivity : 0 ≤ 1/t)] at h
        simpa only [div_eq_mul_inv, one_mul, inv_pow] using h
      _ ≤ A*v^2 + v := add_le_add (mul_le_mul hwr hv2 (by positivity) (by linarith)) hi
      _ ≤ A*(1+v^2+v) := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hv]
      _ ≤ _ := hm
  have bound (c : ℝ) (hc : |c| ≤ P*(1+w^2)) :
      |q1 t r w * c| ≤ D*P*((1+w^2)*E) := by
    rw [abs_mul]
    calc
      _ ≤ (D*E)*(P*(1+w^2)) := mul_le_mul hk hc (abs_nonneg _) (mul_nonneg hD hE)
      _ = _ := by ring
  exact ⟨by simpa only [mul_one] using bound 1 (by simpa using hbig), bound _ hlin, bound _ hquad⟩

noncomputable def q11 (g : ℝ → ℝ) (t r : ℝ) := ∫ w, g w * q1 t r w
noncomputable def q12 (g : ℝ → ℝ) (t r : ℝ) := ∫ w, g w * q7 t r w
noncomputable def q13 (g : ℝ → ℝ) (t r : ℝ) := ∫ w, g w * q8 t r w

private theorem q14 {x₀ : ℝ} {q36 q53 : ℝ → ℝ → ℝ} {B g : ℝ → ℝ}
    (hg : Continuous g) (hg1 : ∀ w, |g w| ≤ 1) (hB : Integrable B)
    (hU : ∀ x, Continuous (q36 x)) (hV : Continuous (q53 x₀))
    (h0 : ∀ w, |q36 x₀ w| ≤ B w)
    (hnear : ∀ᶠ x in 𝓝 x₀, ∀ w, |q53 x w| ≤ B w ∧
        HasDerivAt (fun u => q36 u w) (q53 x w) x) :
    HasDerivAt (fun x => ∫ w, g w * q36 x w) (∫ w, g w * q53 x₀ w) x₀ := by
  have hmul (w c : ℝ) (h : |c| ≤ B w) : ‖g w*c‖ ≤ B w := by
    rw [Real.norm_eq_abs, abs_mul]
    simpa using (mul_le_mul (hg1 w) h (abs_nonneg _) zero_le_one)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x w => g w * q36 x w)
    (F' := fun x w => g w * q53 x w) (bound := B) hnear
    (Eventually.of_forall fun x => (hg.mul (hU x)).aestronglyMeasurable) ?_
    (hg.mul hV).aestronglyMeasurable ?_ hB ?_).2
  · exact hB.mono' (hg.mul (hU x₀)).aestronglyMeasurable (ae_of_all _ fun w => hmul w _ (h0 w))
  · exact ae_of_all _ fun w x hx => hmul w _ (hx w).1
  · exact ae_of_all _ fun w x hx => ((hx w).2.const_mul (g w))

/-- The first and second spatial derivatives and the time derivative pass through the integral. -/
theorem q15 {g : ℝ → ℝ} (hg : Continuous g) (hg1 : ∀ w, |g w| ≤ 1)
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (q11 g t) (q12 g t r) r ∧
    HasDerivAt (q12 g t) (q13 g t r) r ∧
    HasDerivAt (fun u => q11 g u r) (q13 g t r / 2) t := by
  obtain ⟨B,hB,h⟩ := q10 (a := t/2) (b := 2*t) (R := |r|+1)
    (by linarith) (by linarith) (by positivity)
  have ht₁ : t/2 ≤ t := by linarith
  have ht₂ : t ≤ 2*t := by linarith
  have hr : |r| ≤ |r|+1 := by linarith
  have hn : ∀ᶠ x in 𝓝 r, |x| < |r|+1 :=
    (continuous_abs.continuousAt).eventually_lt continuousAt_const (by simp)
  have hu : ∀ᶠ u in 𝓝 t, t/2 < u ∧ u < 2*t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hK (u v : ℝ) : Continuous (q1 u v) := by unfold q1; fun_prop
  have hJ (u v : ℝ) : Continuous (q7 u v) := by unfold q7; exact (hK u v).mul (by fun_prop)
  have hS (u v : ℝ) : Continuous (q8 u v) := by unfold q8; exact (hK u v).mul (by fun_prop)
  have h₀ := fun w => h t r w ht₁ ht₂ hr
  refine ⟨q14 hg hg1 hB (hK t) (hJ t r) (fun w => (h₀ w).1) ?_,
    q14 hg hg1 hB (hJ t) (hS t r) (fun w => (h₀ w).2.1) ?_, ?_⟩
  · filter_upwards [hn] with x hx w
    exact ⟨(h t x w ht₁ ht₂ hx.le).2.1, q2 t x w⟩
  · filter_upwards [hn] with x hx w
    exact ⟨(h t x w ht₁ ht₂ hx.le).2.2, q9 t x w⟩
  · have he : q13 g t r / 2 = ∫ w, g w * (q8 t r w / 2) := by
      unfold q13
      simp only [← mul_div_assoc, integral_div]
    rw [he]
    apply q14 (q36 := fun u => q1 u r) (q53 := fun u w => q8 u r w / 2)
      hg hg1 hB (fun u => hK u r) ((hS t r).div_const _) (fun w => (h₀ w).1)
    filter_upwards [hu] with u hu w
    refine ⟨?_, q4 (by linarith [hu.1]) r w⟩
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith [(h u r w hu.1.le hu.2.le hr).2.2, abs_nonneg (q8 u r w)]

theorem q16 {g : ℝ → ℝ} (hg : Continuous g) (hg1 : ∀ w, |g w| ≤ 1)
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    2 * deriv (fun u => q11 g u r) t = deriv (deriv (q11 g t)) r := by
  have h := q15 hg hg1 ht r
  rw [h.2.2.deriv, show deriv (q11 g t) = q12 g t from
    funext fun x => (q15 hg hg1 ht x).1.deriv, h.2.1.deriv]
  ring


open Real MeasureTheory ProbabilityTheory Set Topology


noncomputable def Φ (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x
noncomputable def φ (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem q17 (x : ℝ) : φ x = (sqrt (2 * π))⁻¹ * exp (-(x^2)/2) := by
  simp [φ, gaussianPDFReal]

theorem q18 (x : ℝ) : Φ x = ∫ t in Iic x, φ t := by
  rw [Φ, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rfl

theorem q19 (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have hi : Integrable φ := integrable_gaussianPDFReal _ _
  have hc : Continuous φ := by unfold φ gaussianPDFReal; fun_prop
  have hfun : Φ = fun z => (∫ t in (0 : ℝ)..z, φ t) + Φ 0 := by
    funext z
    rw [q18 z, q18 0]
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem q20 : StrictMono Φ := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(q19 x).deriv]
  exact gaussianPDFReal_pos _ _ _ one_ne_zero

theorem q21 (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  rw [show φ = fun t => (sqrt (2 * π))⁻¹ * exp (-(t^2)/2) from funext q17]
  have square := (hasDerivAt_id x).pow 2
  apply ((((square.neg.div_const 2).exp).const_mul _).congr_deriv)
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
  ring


open Set Real MeasureTheory


/-- Tangent inequality for normal CDF shifts, on the entire real line.
The normalizing constant of the Gaussian density can be any positive k. -/
theorem q22 {F : ℝ → ℝ} (k : ℝ) (hk : 0 < k)
    (hF : ∀ z, HasDerivAt F (k * exp (-(z^2)/2)) z)
    (a b z : ℝ) (ha : 0 ≤ a) :
    F (z+a) - F (b+a) ≤ exp (-a*b - a^2/2) * (F z - F b) := by
  let slope := fun x : ℝ => exp (-a*x - a^2/2)
  let G := fun x : ℝ => F (x+a) - slope b * F x
  have hd (x : ℝ) : HasDerivAt G (k * exp (-(x^2)/2) * (slope x - slope b)) x := by
    have h := ((hF (x+a)).comp x ((hasDerivAt_id x).add_const a)).sub
      ((hF x).const_mul (slope b))
    apply h.congr_deriv
    dsimp only [slope, id_eq]
    have hpow : -(x^2)/2 + (-a*x - a^2/2) = -((x+a)^2)/2 := by ring
    rw [← hpow, Real.exp_add]
    ring
  have anti : Antitone slope := by
    intro x y hxy
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hxy)]
  have hgc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hgd : Differentiable ℝ G := fun x => (hd x).differentiableAt
  have hm : MonotoneOn G (Iic b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic b) hgc.continuousOn hgd.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonneg (mul_nonneg hk.le (exp_pos _).le)
      (sub_nonneg.mpr (anti (show x ≤ b from Set.mem_Iic.mp (interior_subset hx))))
  have hn : AntitoneOn G (Ici b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici b) hgc.continuousOn hgd.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le (exp_pos _).le)
      (sub_nonpos.mpr (anti (show b ≤ x from Set.mem_Ici.mp (interior_subset hx))))
  have h : G z ≤ G b := by
    rcases le_total z b with hz | hz
    · exact hm (mem_Iic.mpr hz) (mem_Iic.mpr le_rfl) hz
    · exact hn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  dsimp [G, slope] at h
  linarith

/-- Integrating the tangent inequality controls a shift of an arbitrary
profile, including after several Gaussian coordinates have been integrated. -/
theorem q23 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F H : ℝ → ℝ) (x : Ω → ℝ) (b m : ℝ)
    (ht : ∀ z, H z - H b ≤ m * (F z - F b))
    (hF : Integrable (fun ω => F (x ω)) P) (hH : Integrable (fun ω => H (x ω)) P)
    (hb : ∫ ω, F (x ω) ∂P = F b) :
    (∫ ω, H (x ω) ∂P) ≤ H b := by
  have h := integral_mono (μ := P) (hH.sub (integrable_const (H b)))
    ((hF.sub (integrable_const (F b))).const_mul m) (fun ω => ht (x ω))
  change (∫ ω, H (x ω) - H b ∂P) ≤ ∫ ω, m * (F (x ω) - F b) ∂P at h
  rw [integral_sub hH (integrable_const _), integral_const_mul,
    integral_sub hF (integrable_const _), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, hb, sub_self, mul_zero] at h
  linarith


open Filter

noncomputable def q24 := Function.invFun Φ

theorem q25 : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (q19 x).continuousAt

theorem Φ_mem (x : ℝ) : Φ x ∈ Ioo 0 1 :=
  ⟨(cdf_nonneg _ (x-1)).trans_lt (q20 (by linarith : x-1 < x)),
   (q20 (by linarith : x < x+1)).trans_le (cdf_le_one _ _)⟩

theorem Φ_Q {y : ℝ} (hy : y ∈ Ioo 0 1) : Φ (q24 y) = y := by
  have hb : Tendsto Φ atBot (𝓝 0) := tendsto_cdf_atBot _
  have ht : Tendsto Φ atTop (𝓝 1) := tendsto_cdf_atTop _
  obtain ⟨a,ha⟩ := (hb.eventually_lt_const hy.1).exists
  obtain ⟨b,hb⟩ := (ht.eventually_const_lt hy.2).exists
  exact Function.invFun_eq (intermediate_value_univ a b q25 ⟨ha.le,hb.le⟩)

theorem q26 (x : ℝ) : q24 (Φ x) = x := q20.injective (Φ_Q (Φ_mem x))

theorem q27 {y : ℝ} (hy : y ∈ Ioo 0 1) : HasDerivAt q24 (φ (q24 y))⁻¹ y := by
  have hn := Ioo_mem_nhds hy.1 hy.2
  have hc : ContinuousAt q24 y := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      have hx' := q20 hx
      rw [Φ_Q hy] at hx'
      filter_upwards [hn, lt_mem_nhds hx'] with z hz hz'
      exact q20.lt_iff_lt.mp (by rwa [Φ_Q hz])
    · intro x hx
      have hx' := q20 hx
      rw [Φ_Q hy] at hx'
      filter_upwards [hn, gt_mem_nhds hx'] with z hz hz'
      exact q20.lt_iff_lt.mp (by rwa [Φ_Q hz])
  exact HasDerivAt.of_local_left_inverse hc (q19 _) (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
    (by filter_upwards [hn] with x hx; exact Φ_Q hx)

noncomputable abbrev γ := gaussianReal 0 1

noncomputable def q28 (f : ℝ → ℝ) := q24 (∫ x, Φ (f x) ∂γ)

theorem Φ_integrable {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun x => Φ (f x)) γ :=
  (integrable_const (1:ℝ)).mono' (q25.comp hf).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (Φ_mem _).1] using (Φ_mem (f x)).2.le)

theorem q29 {f : ℝ → ℝ} (hf : Continuous f) : (∫ x, Φ (f x) ∂γ) ∈ Ioo 0 1 := by
  have hp {u : ℝ → ℝ} (hu : Integrable u γ) (hp : ∀ x, 0 < u x) : 0 < ∫ x, u x ∂γ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hu]
    have hs : Function.support u = univ := eq_univ_of_forall fun x => (hp x).ne'
    simp [hs]
  refine ⟨hp (Φ_integrable hf) (fun x => (Φ_mem _).1), ?_⟩
  have h := hp ((integrable_const (1:ℝ)).sub (Φ_integrable hf)) (fun x => sub_pos.mpr (Φ_mem _).2)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (Φ_integrable hf)] at h
  simpa using h

theorem Φ_foldG {f : ℝ → ℝ} (hf : Continuous f) : Φ (q28 f) = ∫ x, Φ (f x) ∂γ :=
  Φ_Q (q29 hf)

theorem q30 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a : ℝ} (ha : 0 ≤ a) (hle : ∀ x, f x ≤ g x + a) : q28 f ≤ q28 g + a := by
  apply q20.le_iff_le.mp
  rw [Φ_foldG hf]
  refine (integral_mono (Φ_integrable hf) (Φ_integrable (hg.add_const a))
    (fun x => q20.monotone (hle x))).trans ?_
  apply q23 γ Φ (fun x => Φ (x+a)) g (q28 g)
    (exp (-a * q28 g - a^2/2)) _ (Φ_integrable hg) (Φ_integrable (hg.add_const a)) (Φ_foldG hg).symm
  intro z
  exact q22 _ (by positivity) (fun x => q17 x ▸ q19 x) _ _ _ ha


/-- The chain rule twice for a function composed with the normal CDF.
The input is the first and second spatial derivatives of the probit. -/
theorem q31 {F φ u : ℝ → ℝ} {a : ℝ}
    (hF : ∀ z, HasDerivAt F (φ z) z)
    (hφ : ∀ z, HasDerivAt φ (-z * φ z) z)
    (hu : ∀ z, DifferentiableAt ℝ u z)
    (hd : DifferentiableAt ℝ (deriv u) a) :
    deriv (deriv (F ∘ u)) a =
      φ (u a) * (deriv (deriv u) a - u a * (deriv u a) ^ 2) := by
  have hcomp : deriv (F ∘ u) = fun z => φ (u z) * deriv u z := by
    funext z
    exact ((hF (u z)).comp z (hu z).hasDerivAt).deriv
  rw [hcomp]
  change deriv ((φ ∘ u) * deriv u) a = _
  rw [(((hφ (u a)).comp a (hu a).hasDerivAt).mul hd.hasDerivAt).deriv]
  simp only [Function.comp_apply]
  ring

/-- Convert the scalar q11 equation for a CDF to the quasilinear probit equation. -/
theorem q32 {φ ut uxx u ux : ℝ} (hp : 0 < φ)
    (q11 : 2 * (φ * ut) = φ * (uxx - u * ux ^ 2)) :
    2 * ut = uxx - u * ux ^ 2 := by
  apply mul_left_cancel₀ hp.ne'
  linarith only [q11, mul_assoc (2 : ℝ) φ ut, mul_comm (2 : ℝ) φ,
    mul_assoc φ 2 ut]

/-- Jets at the mixed argument and at the two endpoints. The second
derivative is along the line where both spatial variables move equally. -/
theorem q33
    (z u v gz gu gv zt ut vt zxx uxx vxx : ℝ)
    (hz : 2 * zt = zxx - z * gz ^ 2)
    (hu : 2 * ut = uxx - u * gu ^ 2)
    (hv : 2 * vt = vxx - v * gv ^ 2) :
    (zt - (ut + vt) / 2) - (zxx - (uxx + vxx) / 2) / 2 +
      u * (gz + gu) / 2 * ((gz - gu) / 2) +
      v * (gz + gv) / 2 * ((gz - gv) / 2) +
      gz ^ 2 / 2 * (z - (u + v) / 2) = 0 := by
  linear_combination hz / 2 - hu / 4 - hv / 4

private theorem q34 (q1 b x : ℝ) (hK : 0 ≤ q1)
    (h : |b| ≤ q1 * (1 + |x|)) : -(q1 * (1 + 3 * x ^ 2)) ≤ 2 * b * x := by
  have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg x)
  have h2 := neg_abs_le (b*x)
  rw [abs_mul] at h2
  have h3 := mul_nonneg hK (sq_nonneg (|x| - 1))
  have hx : |x|^2 = x^2 := sq_abs x
  nlinarith [show q1 * |x| ^ 2 = q1 * x ^ 2 by rw [hx]]

/-- Strict supersolution for linearly growing drift on the entire plane.
The left side is the operator on exp((3K+3)t)(1+x²+y²), after division
by the positive exponential. -/
theorem q35 (q1 b₁ b₂ c x y : ℝ) (hK : 0 ≤ q1) (hc : 0 ≤ c)
    (h₁ : |b₁| ≤ q1 * (1 + |x|)) (h₂ : |b₂| ≤ q1 * (1 + |y|)) :
    0 < (3*q1+3) * (1+x^2+y^2) - 2 + 2*b₁*x + 2*b₂*y + c*(1+x^2+y^2) := by
  have h := mul_nonneg hc (show 0 ≤ 1 + x^2 + y^2 by positivity)
  nlinarith [q34 q1 b₁ x hK h₁, q34 q1 b₂ y hK h₂, sq_nonneg x, sq_nonneg y]


open Filter
open scoped NNReal

noncomputable def q36 (f : ℝ → ℝ) (t r : ℝ) := q28 fun w => f (r + sqrt t * w)

theorem q37 (f : ℝ → ℝ) (r : ℝ) : q36 f 0 r = f r := by
  simp [q36, q28, q26]

theorem q38 {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Function.uncurry (q36 f)) := by
  let F := fun (p : ℝ × ℝ) w => Φ (f (p.2 + sqrt p.1 * w))
  have h₁ (p : ℝ × ℝ) : Continuous (F p) := q25.comp (hf.comp (by fun_prop))
  have h₂ (w : ℝ) : Continuous (fun p => F p w) := q25.comp (hf.comp (by fun_prop))
  have hC : Continuous (fun p => ∫ w, F p w ∂γ) := continuous_of_dominated
    (fun p => (h₁ p).aestronglyMeasurable)
    (fun p => ae_of_all _ fun w => (show ‖F p w‖ ≤ 1 by
      change |Φ _| ≤ 1
      rw [abs_of_pos (Φ_mem _).1]
      exact (Φ_mem _).2.le))
    (integrable_const _) (ae_of_all _ h₂)
  apply continuous_iff_continuousAt.mpr
  intro p
  change ContinuousAt (q24 ∘ (fun z => ∫ w, F z w ∂γ)) p
  apply ContinuousAt.comp _ hC.continuousAt
  exact (q27 (q29 (hf.comp (by fun_prop : Continuous (fun w : ℝ => p.2 + sqrt p.1*w))))).continuousAt

theorem q39 {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) : LipschitzWith L (q36 f t) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  rw [Real.dist_eq, abs_sub_le_iff]
  have h (r s : ℝ) : q36 f t r ≤ q36 f t s + L * dist r s := by
    apply q30 (hf.continuous.comp (by fun_prop)) (hf.continuous.comp (by fun_prop)) (by positivity)
    intro w
    have hh := hf.dist_le_mul (r+sqrt t*w) (s+sqrt t*w)
    rw [dist_add_right, Real.dist_eq] at hh
    dsimp only [Function.comp_apply]
    linarith [le_abs_self (f (r+sqrt t*w) - f (s+sqrt t*w))]
  have h₁ := h r s
  have h₂ := h s r
  rw [dist_comm s r] at h₂
  exact ⟨by linarith, by linarith⟩

theorem q40 {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    Φ (q36 f t r) = q11 (Φ ∘ f) t r := by
  rw [q36, Φ_foldG (f := fun w => f (r + sqrt t * w)) (hf.comp (by fun_prop))]
  let v : ℝ≥0 := ⟨t, ht.le⟩
  have hv : v ≠ 0 := by intro he; exact ht.ne' (congrArg NNReal.toReal he)
  have hm : γ.map (fun w => r + sqrt t * w) = gaussianReal r v := by
    rw [show (fun w => r + sqrt t * w) = (r + ·) ∘ (sqrt t * ·) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext
      simp [v, Real.sq_sqrt ht.le]; rfl
  have hc := q25.comp hf
  calc
    _ = ∫ w, (Φ ∘ f) w ∂(γ.map (fun w => r + sqrt t * w)) :=
      (integral_map (by fun_prop) hc.aestronglyMeasurable).symm
    _ = _ := by
      rw [hm, integral_gaussianReal_eq_integral_smul hv]
      apply integral_congr_ae
      apply ae_of_all
      intro w
      change (sqrt (2*π*t))⁻¹ * exp (-(w-r)^2/(2*t)) * (Φ ∘ f) w = (Φ ∘ f) w * q1 t r w
      simp only [sqrt_mul (by positivity : 0 ≤ 2*π), mul_inv, q1]
      ring

/-- The inverse Gaussian CDF transforms the q11 equation into a scalar nonlinear equation. -/
theorem q41 {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    DifferentiableAt ℝ (q36 f t) r ∧ DifferentiableAt ℝ (deriv (q36 f t)) r ∧
    DifferentiableAt ℝ (fun u => q36 f u r) t ∧
    2 * deriv (fun u => q36 f u r) t = deriv (deriv (q36 f t)) r - q36 f t r * (deriv (q36 f t) r)^2 := by
  let g := Φ ∘ f
  have hg : Continuous g := q25.comp hf
  have hg1 (w : ℝ) : |g w| ≤ 1 := by
    change |Φ _| ≤ 1
    rw [abs_of_pos (Φ_mem _).1]
    exact (Φ_mem _).2.le
  have hprob (r : ℝ) : q11 g t r ∈ Ioo 0 1 := q40 hf ht r ▸ Φ_mem _
  have hrep (u r : ℝ) (hu : 0 < u) : q36 f u r = q24 (q11 g u r) := by
    rw [← q40 hf hu, q26]
  have hx (r : ℝ) : HasDerivAt (q36 f t) ((φ (q36 f t r))⁻¹ * q12 g t r) r := by
    rw [funext (fun r => hrep t r ht)]
    exact (q27 (hprob r)).comp r (q15 hg hg1 ht r).1
  have ht_eq : (fun u => q36 f u r) =ᶠ[𝓝 t] fun u => q24 (q11 g u r) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact hrep u r hu
  have htime := ((q27 (hprob r)).comp t (q15 hg hg1 ht r).2.2).congr_of_eventuallyEq ht_eq
  have hxx : DifferentiableAt ℝ (deriv (q36 f t)) r := by
    rw [funext (fun r => (hx r).deriv)]
    apply DifferentiableAt.mul _ (q15 hg hg1 ht r).2.1.differentiableAt
    exact (((q21 _).comp r (hx r)).differentiableAt).inv (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
  refine ⟨(hx r).differentiableAt, hxx, htime.differentiableAt, ?_⟩
  have htcomp := (q19 _).comp t htime.differentiableAt.hasDerivAt
  have ht_eq' : (fun u => q11 g u r) =ᶠ[𝓝 t] Φ ∘ (fun u => q36 f u r) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (q40 hf hu r).symm
  have hd := (htcomp.congr_of_eventuallyEq ht_eq').deriv
  have hxd := q31 q19 q21 (fun r => (hx r).differentiableAt) hxx
  have hx_eq : Φ ∘ q36 f t = q11 g t := funext (q40 hf ht)
  rw [hx_eq] at hxd
  apply q32 (gaussianPDFReal_pos 0 1 (q36 f t r) one_ne_zero)
  change 2 * (φ _ * _) = φ _ * _
  rw [← hd, ← hxd, q16 hg hg1 ht]

open Filter Set Topology


theorem q42 {f : ℝ → ℝ} {a : ℝ}
    (hf : IsLocalMin f a) (hc : ContinuousAt f a) : 0 ≤ deriv (deriv f) a := by
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn hf.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 a] (fun _ => f a) := by
    filter_upwards [hf, hmax] with x hx hy
    exact le_antisymm hy hx
  have h := hconst.deriv.deriv_eq
  simp at h
  linarith

abbrev q43 := ℝ × ℝ × ℝ


open Real

theorem q44 {W : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous fun p : q43 => W p.1 p.2.1 p.2.2)
    (h0 : ∀ r s, 0 ≤ W 0 r s) (hbad : W 1 0 0 < 0)
    {R : ℝ} (hR : 0 < R)
    (hout : ∀ t ∈ Icc (0:ℝ) 1, ∀ r s, R ≤ |r| ∨ R ≤ |s| → 0 ≤ W t r s) :
    ∃ t ∈ Ioc (0:ℝ) 1, ∃ r s, W t r s < 0 ∧
      (∀ᶠ u in 𝓝[<] t, W t r s ≤ W u r s) ∧
      ∀ x y, W t r s ≤ W t x y := by
  let A := Icc (0:ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
  have hcA : IsCompact A := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hq : ((1,0,0) : q43) ∈ A := ⟨⟨by norm_num, le_rfl⟩, ⟨by linarith,hR.le⟩, by linarith,hR.le⟩
  obtain ⟨⟨t,r,s⟩, hp, hm⟩ := hcA.exists_isMinOn ⟨_,hq⟩ hc.continuousOn
  have ht : t ∈ Icc (0:ℝ) 1 := hp.1
  have hw : W t r s < 0 := (hm hq).trans_lt hbad
  have hpos : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hw.not_ge (h0 r s))
  have hglob (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (x y : ℝ) : W t r s ≤ W u x y := by
    by_cases hh : R ≤ |x| ∨ R ≤ |y|
    · exact hw.le.trans (hout u hu x y hh)
    · push Not at hh
      exact hm (show (u,x,y) ∈ A from ⟨hu, abs_le.mp hh.1.le, abs_le.mp hh.2.le⟩)
  refine ⟨t,⟨hpos,ht.2⟩,r,s,hw,?_,hglob t ht⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos), self_mem_nhdsWithin] with u hu hu'
    exact hglob u ⟨hu.le,(show u < t from hu').le.trans ht.2⟩ r s

theorem q45 {f : ℝ → ℝ} {t d : ℝ} (hf : HasDerivAt f d t)
    (hm : ∀ᶠ u in 𝓝[<] t, f t ≤ f u) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  filter_upwards [hm, self_mem_nhdsWithin] with x hx hxt
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr (show x < t from hxt).le)

theorem q46 {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ R > 0, ∀ r s : ℝ, R ≤ |r| ∨ R ≤ |s| →
      M*(1+|r|+|s|) ≤ η*(1+r^2+s^2) := by
  let R := 1+3*M/η
  have hR : 1 ≤ R := by dsimp [R]; linarith [show 0 ≤ 3*M/η by positivity]
  refine ⟨R, by linarith, ?_⟩
  intro r s hs
  let z := max |r| |s|
  have hz : R ≤ z := hs.elim (fun h => h.trans (le_max_left _ _)) (fun h => h.trans (le_max_right _ _))
  have h₁ : 3*M ≤ η*z := by
    have h' : 3*M/η ≤ z := by dsimp [R] at hz; linarith
    linarith [(div_le_iff₀ hη).mp h']
  have hzz : z^2 ≤ r^2+s^2 := by
    rcases le_total |r| |s| with h|h
    · simp only [z, max_eq_right h, sq_abs]; linarith [sq_nonneg r]
    · simp only [z, max_eq_left h, sq_abs]; linarith [sq_nonneg s]
  calc
    _ ≤ M*(3*z) := mul_le_mul_of_nonneg_left (by linarith [show |r| ≤ z from le_max_left _ _, show |s| ≤ z from le_max_right _ _]) hM
    _ ≤ η*z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ z by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hη.le

open Filter Real Set
open scoped NNReal

theorem q47 {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ M ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ r, |q36 f t r| ≤ M * (1+|r|) := by
  have hc : Continuous (fun t : ℝ => |q36 f t 0|) :=
    continuous_abs.comp ((q38 hf.continuous).comp (continuous_id.prodMk continuous_const))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image (f := fun t : ℝ => |q36 f t 0|) hc.continuousOn
  refine ⟨max |B| L, (abs_nonneg B).trans (le_max_left _ _), ?_⟩
  intro t ht r
  have hdiff := (q39 hf t).dist_le_mul r 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdiff
  have hcenter : |q36 f t 0| ≤ max |B| L := (hB (mem_image_of_mem _ ht)).trans ((le_abs_self _).trans (le_max_left _ _))
  calc
    _ ≤ |q36 f t r - q36 f t 0| + |q36 f t 0| := by simpa using abs_add_le (q36 f t r - q36 f t 0) (q36 f t 0)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_max_right |B| (L:ℝ)) (abs_nonneg r)]

private noncomputable def W (z u v : ℝ → ℝ → ℝ) (η A t r s : ℝ) :=
  z t ((r+s)/2) - (u t r + v t s)/2 + η*exp (A*t)*(1+r^2+s^2)


private theorem q48 (z u v : ℝ → ℝ) (hz : Differentiable ℝ z) (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (B r s i j : ℝ) :
    ∀ d : ℝ, HasDerivAt
      (fun e => z (((r+i*e)+(s+j*e))/2) - (u (r+i*e)+v (s+j*e))/2 +
        B*(1+(r+i*e)^2+(s+j*e)^2))
      (deriv z (((r+i*d)+(s+j*d))/2) * ((i+j)/2) -
        (deriv u (r+i*d)*i + deriv v (s+j*d)*j)/2 +
        B*(2*(r+i*d)*i+2*(s+j*d)*j)) d := by
  intro d
  have hr := ((hasDerivAt_id d).const_mul i).const_add r
  have hs := ((hasDerivAt_id d).const_mul j).const_add s
  have hm := (hr.add hs).div_const 2
  have h1 := (hz _).hasDerivAt.comp d hm
  have h2 := (((hu _).hasDerivAt.comp d hr).add ((hv _).hasDerivAt.comp d hs)).div_const 2
  have h3 := ((((hr.pow 2).const_add 1).add (hs.pow 2))).const_mul B
  have h := (h1.sub h2).add h3
  apply h.congr_deriv
  simp [id_eq]

private theorem q49 (z u v : ℝ → ℝ)
    (hz : Differentiable ℝ z) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hzz : Differentiable ℝ (deriv z)) (huu : Differentiable ℝ (deriv u)) (hvv : Differentiable ℝ (deriv v))
    (B r s : ℝ) (H : ∀ x y, z ((r+s)/2) - (u r + v s)/2 + B*(1+r^2+s^2) ≤
      z ((x+y)/2) - (u x+v y)/2 + B*(1+x^2+y^2)) :
    (deriv z ((r+s)/2) - deriv u r)/2 + 2*B*r = 0 ∧
    (deriv z ((r+s)/2) - deriv v s)/2 + 2*B*s = 0 ∧
    0 ≤ deriv (deriv z) ((r+s)/2) - (deriv (deriv u) r + deriv (deriv v) s)/2 + 4*B := by
  let F := fun (i j d : ℝ) => z (((r+i*d)+(s+j*d))/2) - (u (r+i*d)+v (s+j*d))/2 + B*(1+(r+i*d)^2+(s+j*d)^2)
  have hm (i j : ℝ) : IsLocalMin (F i j) 0 := by
    apply Eventually.of_forall
    intro d
    simpa [F] using H (r+i*d) (s+j*d)
  have h (i j d : ℝ) := q48 z u v hz hu hv B r s i j d
  have h₁ (i j : ℝ) := (h i j 0).deriv.symm.trans (hm i j).deriv_eq_zero
  refine ⟨by linarith [show _ from (by simpa using h₁ 1 0 : deriv z ((r+s)/2)*(1/2) - deriv u r / 2 + B*(2*r)=0)],
    by linarith [show _ from (by simpa using h₁ 0 1 : deriv z ((r+s)/2)*(1/2) - deriv v s / 2 + B*(2*s)=0)], ?_⟩
  have hD : deriv (F 1 1) = fun d => deriv z (((r+s)/2)+d) - (deriv u (r+d)+deriv v (s+d))/2 + B*(2*(r+d)+2*(s+d)) := by
    funext d
    rw [(h 1 1 d).deriv]
    simp only [one_mul, mul_one, show ((1:ℝ)+1)/2=1 by norm_num, show (r+d+(s+d))/2 = (r+s)/2+d by ring]
  have hd (x : ℝ) := (hasDerivAt_id (0:ℝ)).const_add x
  have hh1 := (hzz _).hasDerivAt.comp 0 (hd ((r+s)/2))
  have hh2 := (((huu _).hasDerivAt.comp 0 (hd r)).add ((hvv _).hasDerivAt.comp 0 (hd s))).div_const 2
  have hh3 := (((hd r).const_mul 2).add ((hd s).const_mul 2)).const_mul B
  have hh := (hh1.sub hh2).add hh3
  have hmin := q42 (hm 1 1) (h 1 1 0).continuousAt
  rw [hD] at hmin
  have hder := hh.deriv
  simp only [Pi.add_def, Pi.sub_def, Function.comp_def, id_eq, add_zero, mul_one] at hder
  rw [hder] at hmin
  linarith

open Filter Real Set
open scoped NNReal

private theorem q50 {z u v : ℝ} {r s M : ℝ} (hM : 0 ≤ M)
    (hz : |z| ≤ M*(1+|(r+s)/2|)) (hu : |u| ≤ M*(1+|r|)) (hv : |v| ≤ M*(1+|s|)) :
    -(2*M*(1+|r|+|s|)) ≤ z - (u+v)/2 := by
  have hmid : |(r+s)/2| ≤ (|r|+|s|)/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le r s]
  nlinarith [neg_abs_le z, le_abs_self u, le_abs_self v, mul_le_mul_of_nonneg_left hmid hM,
    mul_nonneg hM (abs_nonneg r), mul_nonneg hM (abs_nonneg s)]

private theorem q51 {a x p q L M : ℝ} (hM : 0 ≤ M) (_hL : 0 ≤ L)
    (ha : |a| ≤ M*(1+|x|)) (hp : |p| ≤ L) (hq : |q| ≤ L) :
    |a*(p+q)/2| ≤ M*L*(1+|x|) := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
  have hh := mul_le_mul ha ((abs_add_le p q).trans (add_le_add hp hq)) (abs_nonneg _) (by positivity)
  linarith

/-- Preservation of midpoint concavity under one Gaussian marginal. The quadratic barrier forces a negative minimum into a bounded region. -/
theorem q52 {f g h : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith L g) (hh : LipschitzWith L h)
    (hmid : ∀ r s, (f r + g s)/2 ≤ h ((r+s)/2)) : (q28 f + q28 g)/2 ≤ q28 h := by
  let z := q36 h
  let u := q36 f
  let v := q36 g
  obtain ⟨Mf,hMf,hF⟩ := q47 hf
  obtain ⟨Mg,hMg,hG⟩ := q47 hg
  obtain ⟨Mh,hMh,hH⟩ := q47 hh
  let M := Mf+Mg+Mh
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have bound {q53 a x : ℝ} (ha : a ≤ M) (hx : |q53| ≤ a*(1+|x|)) :=
    hx.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  have hU t ht x := bound (show Mf ≤ M by dsimp [M]; linarith) (hF t ht x)
  have hV t ht x := bound (show Mg ≤ M by dsimp [M]; linarith) (hG t ht x)
  have hZ t ht x := bound (show Mh ≤ M by dsimp [M]; linarith) (hH t ht x)
  let k := M * L
  let A := 3*k+3
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  by_contra! hn
  let δ := (q28 f + q28 g)/2 - q28 h
  have hδ : 0 < δ := sub_pos.mpr hn
  let η := δ/(2*exp A)
  have hη : 0 < η := by dsimp [η]; positivity
  let w := W z u v η A
  have wc : Continuous fun p : q43 => w p.1 p.2.1 p.2.2 := by
    have hcZ := (q38 hh.continuous).comp (f := fun p : q43 => (p.1,(p.2.1+p.2.2)/2)) (by fun_prop)
    have hcU := (q38 hf.continuous).comp (f := fun p : q43 => (p.1,p.2.1)) (by fun_prop)
    have hcV := (q38 hg.continuous).comp (f := fun p : q43 => (p.1,p.2.2)) (by fun_prop)
    exact (hcZ.sub ((hcU.add hcV).div_const 2)).add (by fun_prop : Continuous (fun p : q43 => η*exp (A*p.1)*(1+p.2.1^2+p.2.2^2)))
  have w0 (r s : ℝ) : 0 ≤ w 0 r s := by
    simp only [w,W,z,u,v,q37,mul_zero,exp_zero,mul_one]
    exact add_nonneg (sub_nonneg.mpr (hmid _ _)) (by positivity)
  have w1 : w 1 0 0 < 0 := by
    have h1 (j : ℝ → ℝ) : q36 j 1 0 = q28 j := by simp [q36]
    simp only [w,W,z,u,v,add_zero,zero_div,h1,mul_one,zero_pow (by decide : 2 ≠ 0)]
    have hcancel : η * exp A = δ/2 := by dsimp [η]; field_simp
    rw [hcancel]
    dsimp [δ]
    linarith
  obtain ⟨R,hR,hout⟩ := q46 (M := 2*M) (by positivity) hη
  have hwout (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (r s : ℝ) (hb : R ≤ |r| ∨ R ≤ |s|) : 0 ≤ w t r s := by
    have hE : 1 ≤ exp (A*t) := Real.one_le_exp (mul_nonneg hA ht.1)
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hη.le) (show 0 ≤ 1+r^2+s^2 by positivity)
    have hC := q50 hM (hZ t ht ((r+s)/2)) (hU t ht r) (hV t ht s)
    dsimp only [w,W,z,u,v]
    linarith [hout r s hb]
  obtain ⟨t,ht,r,s,hneg,htmin,hsmin⟩ := q44 wc w0 w1 hR hwout
  let m := (r+s)/2
  let B := η*exp (A*t)
  have hB : 0 < B := by dsimp [B]; positivity
  have Z := q41 hh.continuous ht.1
  have F := q41 hf.continuous ht.1
  have G := q41 hg.continuous ht.1
  have ⟨hr,hs,hdiag⟩ := q49 (z t) (u t) (v t) (fun x => (Z x).1) (fun x => (F x).1) (fun x => (G x).1)
    (fun x => (Z x).2.1) (fun x => (F x).2.1) (fun x => (G x).2.1) B r s hsmin
  have td := (((Z m).2.2.1.hasDerivAt.sub (((F r).2.2.1.hasDerivAt.add
    (G s).2.2.1.hasDerivAt).div_const 2))).add (((((hasDerivAt_id t).const_mul A).exp).const_mul η).mul_const (1+r^2+s^2))
  have htime := q45 td htmin
  let gz := deriv (z t) m
  let gu := deriv (u t) r
  let gv := deriv (v t) s
  let b₁ := u t r * (gz+gu)/2
  let b₂ := v t s * (gz+gv)/2
  let c := gz^2/2
  have H := q33 (z t m) (u t r) (v t s) gz gu gv _ _ _ _ _ _
    (Z m).2.2.2 (F r).2.2.2 (G s).2.2.2
  have hgz : |gz| ≤ L := norm_deriv_le_of_lipschitz (q39 hh t)
  have hgu : |gu| ≤ L := norm_deriv_le_of_lipschitz (q39 hf t)
  have hgv : |gv| ≤ L := norm_deriv_le_of_lipschitz (q39 hg t)
  have htc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have barr := q35 k b₁ b₂ c r s hk hc (q51 hM L.coe_nonneg (hU t htc r) hgz hgu)
    (q51 hM L.coe_nonneg (hV t htc s) hgz hgv)
  change _ - _ + b₁*((gz-gu)/2) + b₂*((gz-gv)/2) + c*(z t m-(u t r+v t s)/2) = 0 at H
  change (gz-gu)/2 + 2*B*r = 0 at hr
  change (gz-gv)/2 + 2*B*s = 0 at hs
  change z t m - (u t r + v t s)/2 + B*(1+r^2+s^2) < 0 at hneg
  change 0 < A*(1+r^2+s^2)-2+2*b₁*r+2*b₂*s+c*(1+r^2+s^2) at barr
  change _ - _ + η * (exp (A*t)*(A*1))*(1+r^2+s^2) ≤ 0 at htime
  have hb' : η * (exp (A*t)*(A*1)) = B*A := by dsimp [B]; ring
  rw [hb'] at htime
  have hN := mul_nonpos_of_nonneg_of_nonpos hc hneg.le
  linarith only [H, mul_pos hB barr, htime, hdiag, hN,
    congrArg (b₁ * ·) hr, congrArg (b₂ * ·) hs]

open Filter Real MeasureTheory Set
open scoped NNReal

abbrev q53 (n : ℕ) := Fin n → ℝ
noncomputable abbrev Γ (n : ℕ) := Measure.pi (fun _ : Fin n => γ)
noncomputable def q54 {n : ℕ} (f : q53 n → ℝ) := q24 (∫ x, Φ (f x) ∂Γ n)
def q55 {n : ℕ} (r : ℝ) (x : q53 n) : q53 (n+1) := (0 : Fin (n+1)).insertNth r x

theorem q56 {n : ℕ} (r s : ℝ) (x y : q53 n) :
    dist (q55 r x) (q55 s y) = max (dist r s) (dist x y) :=
  Fin.dist_insertNth_insertNth (α := fun _ => ℝ) 0 r s x y

private theorem q57 {n : ℕ} {f : q53 (n+1) → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (x : q53 n) :
    LipschitzWith L (fun r => f (q55 r x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  simpa only [q56,dist_self,max_eq_left dist_nonneg] using hf.dist_le_mul (q55 r x) (q55 s x)

private theorem q58 {n : ℕ} {f : q53 (n+1) → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (fun x => q28 (fun r => f (q55 r x))) := by
  have h (x y : q53 n) : q28 (fun r => f (q55 r x)) ≤ q28 (fun r => f (q55 r y)) + L * dist x y := by
    apply q30 (q57 hf x).continuous (q57 hf y).continuous (by positivity)
    intro r
    have h := hf.dist_le_mul (q55 r x) (q55 r y)
    rw [q56,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at h
    linarith [le_abs_self (f (q55 r x) - f (q55 r y))]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  have h₁ := h x y
  have h₂ := h y x
  rw [dist_comm y x] at h₂
  constructor <;> linarith

private theorem q59 {n : ℕ} {f : q53 (n+1) → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    q54 f = q54 (fun x => q28 (fun r => f (q55 r x))) := by
  unfold q54
  congr 1
  simp_rw [Φ_foldG (q57 hf _).continuous]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) 0).symm
  rw [← mp.integral_comp']
  change (∫ p : ℝ × q53 n, Φ (f (e p)) ∂γ.prod (Γ n)) = _
  rw [integral_prod_symm]
  · rfl
  · apply (integrable_const (1:ℝ)).mono'
    · exact (q25.measurable.comp (hf.continuous.measurable.comp e.measurable)).aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Φ_mem _).1]
        exact (Φ_mem _).2.le

/-- Fubini and induction give the functional midpoint inequality for a finite Gaussian product. -/
theorem q60 {n : ℕ} {f g h : q53 n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith L g) (hh : LipschitzWith L h)
    (hm : ∀ x y, (f x+g y)/2 ≤ h (fun i => (x i+y i)/2)) :
    (q54 f + q54 g)/2 ≤ q54 h := by
  induction n with
  | zero =>
    have h0 (j : q53 0 → ℝ) : q54 j = j 0 := by
      unfold q54
      rw [show (fun x => Φ (j x)) = (fun _ => Φ (j 0)) from funext fun x => congrArg (fun y => Φ (j y)) (Subsingleton.elim _ _)]
      simp [q26]
    simpa only [h0, show (fun i : Fin 0 => ((0 : q53 0) i + (0 : q53 0) i)/2) = 0 from Subsingleton.elim _ _] using hm 0 0
  | succ n ih =>
    rw [q59 hf,q59 hg,q59 hh]
    apply ih (q58 hf) (q58 hg) (q58 hh)
    intro x y
    apply q52 (q57 hf x) (q57 hg y) (q57 hh _)
    intro r s
    convert hm (q55 r x) (q55 s y) using 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [q55]

open Filter Real MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

theorem q61 {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} (hf : Continuous f) : Integrable (fun x => Φ (f x)) P :=
  (integrable_const (1:ℝ)).mono' (q25.comp hf).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (Φ_mem _).1] using (Φ_mem (f x)).2.le)

theorem q62 {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} (hf : Continuous f) : (∫ x, Φ (f x) ∂P) ∈ Ioo 0 1 := by
  have hp {u : E → ℝ} (hu : Integrable u P) (hp : ∀ x, 0 < u x) : 0 < ∫ x, u x ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hu]
    have hs : Function.support u = univ := eq_univ_of_forall fun x => (hp x).ne'
    simp [hs]
  refine ⟨hp (q61 hf) (fun x => (Φ_mem _).1), ?_⟩
  have h := hp ((integrable_const (1:ℝ)).sub (q61 hf)) (fun x => sub_pos.mpr (Φ_mem _).2)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (q61 hf)] at h
  simpa using h


theorem Φ_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  have hneg : γ.map (fun z : ℝ => -z) = γ := by simp [γ, gaussianReal_map_neg]
  have he : Φ (-x) = γ.real (Ici x) := by
    rw [Φ, cdf_eq_real]
    change γ.real _ = _
    conv_lhs => rw [← hneg, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext z
    simp
  let : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  rw [he, Φ, cdf_eq_real, ← measureReal_congr (μ := γ) (Iio_ae_eq_Iic (a := x)), ← compl_Iio, measureReal_compl measurableSet_Iio,probReal_univ]

private noncomputable def step (y : ℝ) : ℝ := if 0 < y then 1 else if y < 0 then 0 else Φ 0

private theorem q63 (y : ℝ) : Tendsto (fun k : ℕ => Φ ((k:ℝ)*y)) atTop (𝓝 (step y)) := by
  rcases lt_trichotomy 0 y with h|rfl|h
  · simp only [step,if_pos h]
    exact (tendsto_cdf_atTop _).comp (Tendsto.atTop_mul_const h tendsto_natCast_atTop_atTop)
  · simp [step]
  · simp only [step,if_neg h.not_gt,if_pos h]
    exact (tendsto_cdf_atBot _).comp (Tendsto.atTop_mul_const_of_neg h tendsto_natCast_atTop_atTop)

private noncomputable def limitCDF {n : ℕ} (f : q53 n → ℝ) (a : ℝ) := ∫ x, step (a-f x) ∂Γ n
private noncomputable def smoothCDF {n : ℕ} (f : q53 n → ℝ) (k : ℕ) (a : ℝ) := ∫ x, Φ ((k:ℝ)*(a-f x)) ∂Γ n

private theorem q64 {n : ℕ} {f : q53 n → ℝ} (hf : Continuous f) (a : ℝ) :
    Tendsto (fun k => smoothCDF f k a) atTop (𝓝 (limitCDF f a)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (q25.comp (by fun_prop : Continuous (fun x => (k:ℝ)*(a-f x)))).aestronglyMeasurable)
    (integrable_const _) _ (ae_of_all _ fun x => q63 _)
  exact fun k => ae_of_all _ fun x => by
    change |Φ _| ≤ 1
    rw [abs_of_pos (Φ_mem _).1]
    exact (Φ_mem _).2.le

private theorem q65 {n : ℕ} {f : q53 n → ℝ} (hf : Continuous f) (a : ℝ) :
    (Γ n).real {x | f x < a} ≤ limitCDF f a ∧ limitCDF f a ≤ (Γ n).real {x | f x ≤ a} := by
  have hs : Measurable step := by exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
  have hsi : Integrable (fun x => step (a-f x)) (Γ n) := by
    apply (integrable_const (1:ℝ)).mono' (hs.comp (measurable_const.sub hf.measurable)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change |step (a-f x)| ≤ 1
      unfold step; split_ifs <;> simp [abs_of_pos (Φ_mem 0).1, (Φ_mem 0).2.le]
  have hlt := measurableSet_lt hf.measurable (measurable_const (a := a))
  have hle := measurableSet_le hf.measurable (measurable_const (a := a))
  have hind (s : Set (q53 n)) (hs : MeasurableSet s) :
      (Γ n).real s = ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂Γ n := by simp [integral_indicator hs]
  rw [hind _ hlt,hind _ hle]
  constructor
  · apply integral_mono ((integrable_const _).indicator hlt) hsi
    intro x
    simp only [indicator,mem_ofPred_eq,step]
    split_ifs <;> linarith [(Φ_mem 0).1,(Φ_mem 0).2]
  · apply integral_mono hsi ((integrable_const _).indicator hle)
    intro x
    simp only [indicator,mem_ofPred_eq,step]
    split_ifs <;> linarith [(Φ_mem 0).1,(Φ_mem 0).2]

private theorem q66 {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {f : E → ℝ} (hf : Integrable f P) {a : ℝ}
    (h : ∀ s > 0, P.real {x | f x < a-s} ≤ P.real {x | a+s ≤ f x}) :
    a ≤ ∫ x, f x ∂P := by
  let l := fun x => max (a-f x) 0
  let r := fun x => max (f x-a) 0
  have hl : Integrable l P := ((integrable_const a).sub hf).pos_part
  have hr : Integrable r P := (hf.sub (integrable_const a)).pos_part
  have hl0 : 0 ≤ᵐ[P] l := ae_of_all _ fun _ => le_max_right _ _
  have hr0 : 0 ≤ᵐ[P] r := ae_of_all _ fun _ => le_max_right _ _
  have hlr : ∫ x, l x ∂P ≤ ∫ x, r x ∂P := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hr0)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hl hl0, ofReal_integral_eq_lintegral_ofReal hr hr0,
      lintegral_eq_lintegral_meas_lt P hl0 hl.aemeasurable, lintegral_eq_lintegral_meas_le P hr0 hr.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have H := h s hs'
    rw [measureReal_def, measureReal_def, ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] at H
    convert H using 2 <;> ext x <;> simp [l,r,not_le.mpr hs',hs'.not_gt] <;> constructor <;> intro hh <;> linarith
  have heq : (fun x => r x - l x) = (fun x => f x - a) := by
    funext x; dsimp [r,l]; rcases le_total (f x) a with hh|hh <;> simp [max_def] <;> split_ifs <;> linarith
  have he := congrArg (fun j : E → ℝ => ∫ x, j x ∂P) heq
  simp only [integral_sub hr hl, integral_sub hf (integrable_const a), integral_const,probReal_univ,one_smul] at he
  linarith

open Filter Real MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

/-- If the probability below a is less than one half, reflection bounds the lower tail by the upper tail. Integrating the tails gives the mean bound. -/
theorem q67 {n : ℕ} {f : q53 n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hm : ∀ x y, f (fun i => (x i + y i)/2) ≤ (f x+f y)/2)
    (hi : Integrable f (Γ n)) {a : ℝ} (ha : (Γ n).real {x | f x ≤ a} < 1/2) : a ≤ ∫ x, f x ∂Γ n := by
  have hΦ0 : Φ 0 = 1/2 := by have h := Φ_neg 0; rw [neg_zero] at h; linarith
  have hn := (q64 hf.continuous a).eventually_lt_const ((q65 hf.continuous a).2.trans_lt ha)
  apply q66 hi
  intro s hs
  have hl : limitCDF f (a-s) + limitCDF f (a+s) ≤ 1 := by
    apply le_of_tendsto ((q64 hf.continuous (a-s)).add (q64 hf.continuous (a+s)))
    filter_upwards [hn] with k hk
    let H := fun (v : ℝ) (x : q53 n) => (k:ℝ)*(v-f x)
    have hL (v : ℝ) : LipschitzWith ((k:ℝ≥0)*L) (H v) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [H,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),NNReal.coe_mul, NNReal.coe_natCast]
      rw [show v-f x-(v-f y)=f y-f x by ring,abs_sub_comm]
      simpa only [← mul_assoc, Real.dist_eq] using mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (Nat.cast_nonneg (α := ℝ) k)
    have h := q60 (hL (a-s)) (hL (a+s)) (hL a) (by
      intro x y; dsimp [H]; nlinarith [mul_le_mul_of_nonneg_left (hm x y) (Nat.cast_nonneg (α := ℝ) k)])
    have hF (v : ℝ) : Φ (q54 (H v)) = smoothCDF f k v := Φ_Q (q62 (hL v).continuous)
    have hneg : q54 (H a) < 0 := q20.lt_iff_lt.mp (by rwa [hF,hΦ0])
    have hle : q54 (H (a-s)) ≤ -q54 (H (a+s)) := by linarith
    have hr := q20.monotone hle
    rw [Φ_neg, hF, hF] at hr
    linarith
  have H1 := (q65 hf.continuous (a-s)).1
  have H2 := (q65 hf.continuous (a+s)).1
  have H3 := measureReal_add_measureReal_compl (μ := Γ n) (measurableSet_lt hf.continuous.measurable (measurable_const (a := a+s)))
  rw [probReal_univ,show {x | f x < a+s}ᶜ = {x | a+s ≤ f x} by ext; simp] at H3
  linarith

theorem q68 {n : ℕ} {f : q53 n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hm : ∀ x y, f (fun i => (x i+y i)/2) ≤ (f x+f y)/2)
    (hi : Integrable f (Γ n))
    (hfull : ∀ a b : ℝ, a < b → 0 < (Γ n).real {x | a < f x ∧ f x < b})
    {m : ℝ} (hmedian : 1/2 ≤ (Γ n).real {x | m ≤ f x}) : m ≤ ∫ x, f x ∂Γ n := by
  by_contra! hbad
  obtain ⟨a,ha,ham⟩ := exists_between hbad
  apply ha.not_ge (q67 hf hm hi ?_)
  let q8 := {x | a < f x ∧ f x < m}
  let T := {x | m ≤ f x}
  have hdis : Disjoint q8 T := disjoint_left.mpr fun x hx hy => hx.2.not_ge hy
  have hmeas : MeasurableSet T := measurableSet_le measurable_const hf.continuous.measurable
  have hin : q8 ∪ T ⊆ {x | f x ≤ a}ᶜ := by
    rintro x (hx|hx)
    · exact hx.1.not_ge
    · exact (ham.trans_le hx).not_ge
  have h := measureReal_mono (μ := Γ n) hin
  rw [measureReal_union hdis hmeas,measureReal_compl (measurableSet_le hf.continuous.measurable measurable_const),probReal_univ] at h
  have hs : 0 < (Γ n).real q8 := hfull a m ham
  change 1/2 ≤ (Γ n).real T at hmedian
  linarith

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators


/-- The root only gives laws of the coordinate logarithms. These laws already
give the measurability required by the finite-product independence theorem. -/
theorem q69 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (x : Fin n → Ω → ℝ) (μ : ℝ) (v : NNReal)
    (hi : iIndepFun x P)
    (hl : ∀ i, P.map (fun ω => log (x i ω)) = gaussianReal μ v) :
    P.map (fun ω i => log (x i ω)) = Measure.pi (fun _ : Fin n => gaussianReal μ v) := by
  let L := fun (i : Fin n) (ω : Ω) => log (x i ω)
  have hm (i) : AEMeasurable (L i) P := by
    apply AEMeasurable.of_map_ne_zero
    change P.map (fun ω => log (x i ω)) ≠ 0
    rw [hl i]
    exact IsProbabilityMeasure.ne_zero _
  have hL : iIndepFun L P := hi.comp (fun _ => log) (fun _ => measurable_log)
  exact (hL.map_fun_eq_pi_map hm).trans (congrArg Measure.pi (funext hl))

/-- Cauchy--Schwarz in precisely the form needed for midpoint convexity. -/
theorem q70 {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ i, exp ((u i + v i) / 2)) ^ 2 ≤ (∑ i, exp (u i)) * ∑ i, exp (v i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; positivity
  · intro i _; positivity
  · intro i _
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    apply le_of_eq
    congr 1
    ring

/-- Passing from the multiplicative midpoint inequality to logarithms. -/
theorem q71 {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℝ) :
    log (∑ i, exp ((u i + v i) / 2)) ≤
      (log (∑ i, exp (u i)) + log (∑ i, exp (v i))) / 2 := by
  have hs (w : ι → ℝ) : 0 < ∑ i, exp (w i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have h := Real.log_le_log (sq_pos_of_pos (hs (fun i => (u i + v i) / 2)))
    (q70 u v)
  rw [Real.log_pow, Real.log_mul (hs u).ne' (hs v).ne'] at h
  norm_num at h
  linarith

/-- Strictness follows from nonconstancy of the log mean. -/
theorem q72 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (he : Integrable (Real.exp ∘ f) P)
    (hnc : ¬ f =ᵐ[P] Function.const Ω (∫ ω, f ω ∂P)) :
    Real.exp (∫ ω, f ω ∂P) < ∫ ω, Real.exp (f ω) ∂P := by
  have h := strictConvexOn_exp.ae_eq_const_or_map_average_lt
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all P fun _ => Set.mem_univ _) hf he
  simpa only [average_eq_integral] using h.resolve_left (by simpa only [average_eq_integral] using hnc)


open Real MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

noncomputable def q73 {n : ℕ} (μ σ : ℝ) (x : q53 n) :=
  log (∑ i, exp (μ+σ*x i)) - log n

private theorem q74 {n : ℕ} [Nonempty (Fin n)] (u : q53 n) : 0 < ∑ i, exp (u i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

private theorem q75 {n : ℕ} (hn : 0 < n) (μ σ : ℝ) (x : q53 n) :
    exp (q73 μ σ x) = (1/(n:ℝ))*∑ i, exp (μ+σ*x i) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [q73, exp_sub, exp_log (q74 _),exp_log (Nat.cast_pos.mpr hn)]
  ring

private theorem q76 {n : ℕ} (hn : 0 < n) (μ σ : ℝ) (hσ : 0 < σ) :
    LipschitzWith σ.toNNReal (q73 (n := n) μ σ) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have bound (x y : q53 n) : q73 μ σ x - q73 μ σ y ≤ σ*dist x y := by
    have he (i : Fin n) : exp (μ+σ*x i) ≤ exp (σ*dist x y)*exp (μ+σ*y i) := by
      rw [← exp_add,exp_le_exp]
      have h := dist_le_pi_dist x y i
      rw [Real.dist_eq] at h
      nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hσ.le]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => he i)
    rw [← Finset.mul_sum] at hs
    have hlog := log_le_log (q74 _) hs
    rw [log_mul (exp_pos _).ne' (q74 _).ne', log_exp] at hlog
    dsimp [q73]; linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff,Real.coe_toNNReal _ hσ.le]
  exact ⟨bound x y,by simpa only [dist_comm y x] using bound y x⟩

private theorem q77 {n : ℕ} (hn : 0 < n) (μ σ : ℝ) (x y : q53 n) :
    q73 μ σ (fun i => (x i+y i)/2) ≤ (q73 μ σ x + q73 μ σ y)/2 := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h := q71 (fun i => μ+σ*x i) (fun i => μ+σ*y i)
  simp only [show ∀ i, (μ+σ*x i+(μ+σ*y i))/2 = μ+σ*((x i+y i)/2) by intro i;ring] at h
  dsimp [q73]; linarith

private theorem q78 {n : ℕ} (hn : 0 < n) (μ σ : ℝ) (hσ : 0 < σ) :
    ∀ a b : ℝ, a < b → 0 < (Γ n).real {x | a < q73 μ σ x ∧ q73 μ σ x < b} := by
  let : Measure.IsOpenPosMeasure γ := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  intro a b hab
  let q := ((a+b)/2-μ)/σ
  have hq : q73 μ σ (fun _ : Fin n => q) = (a+b)/2 := by
    dsimp [q73]
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,log_mul (Nat.cast_pos.mpr hn).ne' (exp_pos _).ne',log_exp]
    dsimp [q]; field_simp; ring
  have ho := (isOpen_Ioo (a := a) (b := b)).preimage (q76 hn μ σ hσ).continuous
  have hp := ho.measure_pos (Γ n) (show ((q73 μ σ) ⁻¹' Ioo a b).Nonempty from ⟨fun _ => q, by change a < _ ∧ _ < b; rw [hq]; constructor <;> linarith⟩)
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

private theorem q79 {n : ℕ} (hn : 0 < n) (μ σ : ℝ) (hσ : 0 < σ) :
    Integrable (q73 (n := n) μ σ) (Γ n) ∧ Integrable (exp ∘ q73 (n := n) μ σ) (Γ n) := by
  let f := q73 (n := n) μ σ
  have hf := q76 hn μ σ hσ
  have hid : Integrable (fun x : q53 n => x) (Γ n) := Integrable.of_eval (fun i => integrable_eval (μ := fun _ => γ) IsGaussian.integrable_id)
  constructor
  · apply ((integrable_const |f 0|).add (hid.norm.const_mul σ)).mono' hf.continuous.aestronglyMeasurable
    apply ae_of_all
    intro x
    have hh := hf.dist_le_mul x 0
    rw [Real.dist_eq,dist_zero_right,Real.coe_toNNReal _ hσ.le] at hh
    have htri := abs_add_le (f x-f 0) (f 0)
    change |f x| ≤ |f 0|+σ*‖x‖
    rw [sub_add_cancel] at htri
    linarith
  · have hx (i : Fin n) : Integrable (fun x : q53 n => exp (σ*x i)) (Γ n) :=
      integrable_comp_eval (μ := fun _ => γ) (integrable_exp_mul_gaussianReal σ)
    have hi := (integrable_finsetSum Finset.univ (fun i _ => (hx i).const_mul (exp μ))).const_mul (1/(n:ℝ))
    apply hi.congr
    exact ae_of_all _ fun x => by simp [Function.comp_apply,q75 hn,exp_add]

theorem q80 {n : ℕ} (hn : 0 < n) (μ σ : ℝ) (hσ : 0 < σ) (m : ℝ)
    (hm : 1/2 ≤ (Γ n).real {x | m ≤ exp (q73 μ σ x)}) :
    m < ∫ x, exp (q73 μ σ x) ∂Γ n := by
  let f := q73 (n := n) μ σ
  let c := ∫ x, f x ∂Γ n
  have ⟨hi,he⟩ := q79 hn μ σ hσ
  have hfull := q78 hn μ σ hσ
  have hnc : ¬ f =ᵐ[Γ n] Function.const (q53 n) c := by
    intro hc
    have hz : (Γ n) {x | c+1 < f x ∧ f x < c+2} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hc] with x hx
      change f x = c at hx
      change ¬ (_ ∧ _)
      rintro ⟨h,_⟩; change c+1 < f x at h; rw [hx] at h; linarith
    have H := hfull (c+1) (c+2) (by linarith)
    change 0 < ((Γ n) {x | c+1 < f x ∧ f x < c+2}).toReal at H
    simp [hz] at H
  have hs : exp c < ∫ x, exp (f x) ∂Γ n := q72 _ hi he hnc
  apply lt_of_le_of_lt _ hs
  by_cases hp : 0 < m
  · have hset : {x | m ≤ exp (f x)} = {x | log m ≤ f x} := by
      ext x; exact (log_le_iff_le_exp hp).symm
    change 1/2 ≤ (Γ n).real {x | m ≤ exp (f x)} at hm
    rw [hset] at hm
    exact (log_le_iff_le_exp hp).mp (q68 (q76 hn μ σ hσ) (q77 hn μ σ) hi hfull hm)
  · exact (not_lt.mp hp).trans (exp_pos _).le
end N

open N Real MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_271503.main := by
  intro n hn μ σ hσ Ω _ _ x hind hpos hlaw m _ hmed
  let P := (ℙ : Measure Ω)
  let v := (σ^2).toNNReal
  let logs := fun ω (i : Fin n) => log (x i ω)
  let affine := fun (z : q53 n) (i : Fin n) => μ+σ*z i
  let meanExp := fun z : q53 n => (1/(n:ℝ))*∑ i, exp (z i)
  let Y := fun ω => (1/(n:ℝ))*∑ i, x i ω
  have haff : MeasurePreserving (fun w : ℝ => μ+σ*w) γ (gaussianReal μ v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun w : ℝ => μ+σ*w) = (μ+·) ∘ (σ*·) by rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul,gaussianReal_map_const_add]
    congr 1
    · ring
    · ext
      simp [v,Real.coe_toNNReal _ (sq_nonneg σ)]
  have hp : MeasurePreserving affine (Γ n) (Measure.pi (fun _ : Fin n => gaussianReal μ v)) :=
    measurePreserving_pi _ _ fun _ => haff
  have hlogs : P.map logs = Measure.pi (fun _ : Fin n => gaussianReal μ v) := q69 P x μ v hind hlaw
  have hid : IdentDistrib logs affine P (Γ n) := ⟨AEMeasurable.of_map_ne_zero (hlogs ▸ IsProbabilityMeasure.ne_zero _),
    hp.measurable.aemeasurable,hlogs.trans hp.map_eq.symm⟩
  have hmean := hid.comp (u := meanExp) (by dsimp [meanExp]; fun_prop)
  have heq : meanExp ∘ logs =ᵐ[P] Y := by
    filter_upwards [ae_all_iff.mpr hpos] with ω hω
    dsimp [meanExp,logs,Y]
    simp only [exp_log (hω _)]
  have hy := (IdentDistrib.of_ae_eq hmean.aemeasurable_fst heq).symm.trans hmean
  have hfun : meanExp ∘ affine = fun z => exp (q73 μ σ z) := by
    funext z
    exact (q75 hn μ σ z).symm
  rw [hfun] at hy
  have hprob := congrArg ENNReal.toReal (hy.measure_mem_eq (measurableSet_Ici (a := m)))
  change P.real {ω | m ≤ Y ω} = (Γ n).real {z | m ≤ exp (q73 μ σ z)} at hprob
  change 1/2 ≤ P.real {ω | m ≤ Y ω} at hmed
  change m < ∫ ω, Y ω ∂P
  rw [hy.integral_eq]
  exact q80 hn μ σ hσ m (hprob ▸ hmed)
