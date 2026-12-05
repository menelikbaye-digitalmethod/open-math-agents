import OMAStatements.S_mo_269849

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical

namespace OMA.P_mo_269849

open OMA.S_mo_269849

/-! ### Part 1: Gaussian tail integral and closed-form Mills-ratio bounds -/

private noncomputable def stdTail (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, Real.exp (-t ^ 2 / 2)

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) volume := by
  have h : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hc : (√(2 * Real.pi)) ≠ 0 := by positivity
  have hmul : Integrable (fun t : ℝ => √(2 * Real.pi) * gaussianPDFReal 0 1 t) volume :=
    h.const_mul _
  refine hmul.congr (ae_of_all _ fun t => ?_)
  simp [gaussianPDFReal_def, mul_comm]
  field_simp [hc]

private lemma stdTail_nonneg (x : ℝ) : 0 ≤ stdTail x :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le

private lemma gaussianReal_Iio_zero_eq_stdTail {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v (Set.Iio 0) =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * stdTail (μ / √(v : ℝ))) := by
  set σ : ℝ := √(v : ℝ)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hvpos
  have hσne : σ ≠ 0 := hσpos.ne'
  let f : ℝ → ℝ := fun x => (-σ⁻¹) * (x + (-μ))
  have hf_meas : Measurable f := by fun_prop
  have hpre : Set.Iio (0 : ℝ) = f ⁻¹' Set.Ioi (μ / σ) := by
    ext x
    simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi, f]
    constructor
    · intro hx
      have h1 : (-σ⁻¹) * (x + (-μ)) = (μ - x) / σ := by field_simp [hσne]; ring
      rw [h1]
      exact div_lt_div_of_pos_right (by linarith) hσpos
    · intro hx
      have h1 : (-σ⁻¹) * (x + (-μ)) = (μ - x) / σ := by field_simp [hσne]; ring
      rw [h1, div_lt_div_iff_of_pos_right hσpos] at hx
      linarith
  have hmap : (gaussianReal μ v).map f = gaussianReal 0 1 := by
    have hcomp : f = (fun y => (-σ⁻¹) * y) ∘ (fun x => x + (-μ)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_add_const, gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, σ]
      rw [neg_sq, inv_pow, Real.sq_sqrt hvpos.le]
      field_simp [hvpos.ne']
  rw [hpre, ← Measure.map_apply hf_meas measurableSet_Ioi, hmap,
    gaussianReal_apply_eq_integral 0 one_ne_zero]
  congr 1
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t = (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    intro t
    simp [gaussianPDFReal_def]
  simp_rw [hpdf, integral_const_mul, stdTail]

private lemma gaussianReal_Iic_zero_eq_Iio {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v (Set.Iic 0) = gaussianReal μ v (Set.Iio 0) := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hsub : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
    ext x
    simp [le_iff_lt_or_eq]
  refine le_antisymm ?_ (measure_mono Set.Iio_subset_Iic_self)
  rw [hsub]
  calc gaussianReal μ v (Set.Iio 0 ∪ {0})
      ≤ gaussianReal μ v (Set.Iio 0) + gaussianReal μ v {0} := measure_union_le _ _
    _ = gaussianReal μ v (Set.Iio 0) := by simp [measure_singleton]

private lemma tendsto_inv_mul_exp_neg_sq_div_two (c : ℝ) :
    Tendsto (fun t : ℝ => c * Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => (1 + t ^ 2 / 2)⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
        simpa [add_comm] using Real.add_one_le_exp (t ^ 2 / 2)
      have hpos : 0 < 1 + t ^ 2 / 2 := by positivity
      calc Real.exp (-t ^ 2 / 2) = (Real.exp (t ^ 2 / 2))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
        _ ≤ (1 + t ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
    · have hinf : Tendsto (fun t : ℝ => 1 + t ^ 2 / 2) atTop atTop :=
        tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num))
      exact tendsto_inv_atTop_zero.comp hinf
  simpa using h0.const_mul c

private lemma stdTail_le_inv_mul_exp {x : ℝ} (hx : 0 < x) :
    stdTail x ≤ x⁻¹ * Real.exp (-x ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => -x⁻¹ * Real.exp (-t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t => (t / x) * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa [neg_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        (hp.neg.div_const 2)
    have h2 : HasDerivAt g ((-x⁻¹) * (Real.exp (-t ^ 2 / 2) * (-t))) t :=
      (h1.exp).const_mul (-x⁻¹)
    convert h2 using 1
    simp only [g']
    ring
  have hg'pos : ∀ t ∈ Set.Ioi x, 0 ≤ g' t := by
    intro t ht
    have htpos : 0 < t := hx.trans ht
    dsimp only [g']
    positivity
  have htend : Tendsto g atTop (𝓝 0) := tendsto_inv_mul_exp_neg_sq_div_two (-x⁻¹)
  have hint_g' : IntegrableOn g' (Set.Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'pos htend
  have hint_f : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Ioi x) :=
    integrable_exp_neg_sq_div_two.integrableOn
  have hmono : stdTail x ≤ ∫ t in Set.Ioi x, g' t := by
    refine setIntegral_mono_on hint_f hint_g' measurableSet_Ioi fun t ht => ?_
    dsimp only [g']
    have h1 : 1 ≤ t / x := (one_le_div hx).mpr ht.le
    nlinarith [Real.exp_pos (-t ^ 2 / 2)]
  have heval : ∫ t in Set.Ioi x, g' t = 0 - g x :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'pos htend
  rw [heval] at hmono
  simpa [g] using hmono

private lemma stdTail_two_le :
    stdTail 2 ≤ (3 / 7 : ℝ) * Real.exp (-2) := by
  let g : ℝ → ℝ := fun t => -((t ^ 2 + 2) / (t ^ 3 + 3 * t)) * Real.exp (-t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t => (1 + 6 / (t ^ 3 + 3 * t) ^ 2) * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (2 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hden : t ^ 3 + 3 * t ≠ 0 := by positivity
    have hnum : HasDerivAt (fun u : ℝ => u ^ 2 + 2) (2 * t) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hp.add_const (2 : ℝ)
    have hden_d : HasDerivAt (fun u : ℝ => u ^ 3 + 3 * u) (3 * t ^ 2 + 3) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have h2 : HasDerivAt (fun u : ℝ => 3 * u) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      exact h1.add h2
    have hq : HasDerivAt (fun u : ℝ => -((u ^ 2 + 2) / (u ^ 3 + 3 * u)))
        (-((2 * t * (t ^ 3 + 3 * t) - (t ^ 2 + 2) * (3 * t ^ 2 + 3)) / (t ^ 3 + 3 * t) ^ 2)) t :=
      (hnum.div hden_d hden).neg
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t := by
      have hp : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        simpa [neg_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
          (h2.neg.div_const 2)
      exact hp.exp
    refine (hq.mul hexp).congr_deriv ?_
    dsimp only [g']
    have hden2 : (t ^ 3 + 3 * t) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    field_simp
    ring
  have hg'pos : ∀ t ∈ Set.Ioi (2 : ℝ), 0 ≤ g' t := by
    intro t ht
    have htpos : 0 < t := lt_trans (by norm_num) ht
    dsimp only [g']
    positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => Real.exp (-t ^ 2 / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
      have hden_pos : 0 < t ^ 3 + 3 * t := by positivity
      have hle : (t ^ 2 + 2) / (t ^ 3 + 3 * t) ≤ 1 := by
        rw [div_le_one hden_pos]
        nlinarith
      dsimp only [g]
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_pos (-t ^ 2 / 2)]
    · simpa using tendsto_inv_mul_exp_neg_sq_div_two 1
  have hint_g' : IntegrableOn g' (Set.Ioi 2) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'pos htend
  have hint_f : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Ioi 2) :=
    integrable_exp_neg_sq_div_two.integrableOn
  have hmono : stdTail 2 ≤ ∫ t in Set.Ioi (2 : ℝ), g' t := by
    refine setIntegral_mono_on hint_f hint_g' measurableSet_Ioi fun t ht => ?_
    dsimp only [g']
    have h6 : 0 ≤ 6 / (t ^ 3 + 3 * t) ^ 2 := by positivity
    nlinarith [Real.exp_pos (-t ^ 2 / 2)]
  have heval : ∫ t in Set.Ioi (2 : ℝ), g' t = 0 - g 2 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'pos htend
  rw [heval] at hmono
  calc stdTail 2 ≤ 0 - g 2 := hmono
    _ = (3 / 7 : ℝ) * Real.exp (-2) := by
      dsimp only [g]
      norm_num

private lemma le_stdTail_one :
    (1 / 2 : ℝ) * Real.exp (-(1 / 2)) ≤ stdTail 1 := by
  let g : ℝ → ℝ := fun t => -(t / (t ^ 2 + 1)) * Real.exp (-t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t => ((t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have hden : t ^ 2 + 1 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have hden_d : HasDerivAt (fun u : ℝ => u ^ 2 + 1) (2 * t) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hp.add_const (1 : ℝ)
    have hq : HasDerivAt (fun u : ℝ => -(u / (u ^ 2 + 1)))
        (-((1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2)) t :=
      (hnum.div hden_d hden).neg
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t := by
      have hp : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        simpa [neg_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
          (h2.neg.div_const 2)
      exact hp.exp
    refine (hq.mul hexp).congr_deriv ?_
    dsimp only [g']
    have hden2 : (t ^ 2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    field_simp
    ring
  have hg'pos : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ g' t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    dsimp only [g']
    have hnum_pos : 0 ≤ t ^ 4 + 2 * t ^ 2 - 1 := by nlinarith [sq_nonneg t]
    positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => Real.exp (-t ^ 2 / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hden_pos : 0 < t ^ 2 + 1 := by positivity
      have hle : t / (t ^ 2 + 1) ≤ 1 := by
        rw [div_le_one hden_pos]
        nlinarith
      dsimp only [g]
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_pos (-t ^ 2 / 2)]
    · simpa using tendsto_inv_mul_exp_neg_sq_div_two 1
  have hint_g' : IntegrableOn g' (Set.Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'pos htend
  have hint_f : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Ioi 1) :=
    integrable_exp_neg_sq_div_two.integrableOn
  have hmono : ∫ t in Set.Ioi (1 : ℝ), g' t ≤ stdTail 1 := by
    refine setIntegral_mono_on hint_g' hint_f measurableSet_Ioi fun t _ => ?_
    dsimp only [g']
    have hle : (t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    nlinarith [Real.exp_pos (-t ^ 2 / 2)]
  have heval : ∫ t in Set.Ioi (1 : ℝ), g' t = 0 - g 1 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'pos htend
  rw [heval] at hmono
  calc (1 / 2 : ℝ) * Real.exp (-(1 / 2)) = 0 - g 1 := by
        dsimp only [g]
        norm_num
    _ ≤ stdTail 1 := hmono

private lemma gaussianReal_Ioo_pos {μ a b : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hab : a < b) :
    0 < gaussianReal μ v (Set.Ioo a b) := by
  rw [gaussianReal_apply_eq_integral μ hv, ENNReal.ofReal_pos]
  have hint : IntegrableOn (gaussianPDFReal μ v) (Set.Ioo a b) :=
    (integrable_gaussianPDFReal μ v).integrableOn
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => gaussianPDFReal_nonneg μ v x) hint]
  have hsupp : Function.support (gaussianPDFReal μ v) = Set.univ := by
    ext x
    simp [(gaussianPDFReal_pos μ v x hv).ne']
  rw [hsupp, Set.univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma gaussianReal_Iio_pos {μ c : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    0 < gaussianReal μ v (Set.Iio c) :=
  lt_of_lt_of_le (gaussianReal_Ioo_pos hv (by linarith : c - 1 < c))
    (measure_mono fun _ hx => hx.2)

/-! ### Part 2: General positive-drift Gaussian random walks -/

private lemma measurable_walk {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (walk X n) := by
  unfold walk
  exact Finset.measurable_sum _ fun i _ => hX i

private lemma walk_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v)
    (n : ℕ) :
    P.map (walk X n) = gaussianReal (n * μ) (n * v) := by
  induction n with
  | zero =>
    have h0 : walk X 0 = fun _ => (0 : ℝ) := by
      ext ω
      simp [walk]
    rw [h0, Measure.map_const, measure_univ, one_smul]
    simp [gaussianReal_zero_var]
  | succ n ih =>
    have hsucc : walk X (n + 1) = walk X n + X n := by
      ext ω
      simp [walk, Finset.sum_range_succ]
    have hind : IndepFun (walk X n) (X n) P := by
      have h' := hX_indep.indepFun_sum_range_succ hX_meas n
      convert h' using 1
      ext ω
      simp [walk]
    rw [hsucc, gaussianReal_add_gaussianReal_of_indepFun hind ih (hX_law n)]
    congr 1
    · push_cast; ring
    · push_cast; ring

private lemma walk_sub_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v)
    {m n : ℕ} (hmn : m ≤ n) :
    P.map (fun ω => walk X n ω - walk X m ω) =
      gaussianReal ((n - m : ℕ) * μ) ((n - m : ℕ) * v) := by
  let X' : ℕ → Ω → ℝ := fun k => X (m + k)
  have hX'_meas : ∀ k, Measurable (X' k) := fun k => hX_meas (m + k)
  have hX'_indep : iIndepFun X' P :=
    hX_indep.precomp (add_right_injective m)
  have hX'_law : ∀ k, P.map (X' k) = gaussianReal μ v := fun k => hX_law (m + k)
  have heq : (fun ω => walk X n ω - walk X m ω) = walk X' (n - m) := by
    ext ω
    have hsum : walk X n ω = walk X m ω + walk X' (n - m) ω := by
      have hnm : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
      conv_lhs => rw [hnm]
      simp [walk, X', Finset.sum_range_add]
    linarith
  rw [heq]
  exact walk_map_eq hX'_meas hX'_indep hX'_law (n - m)

private lemma ae_walk_injective {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v) :
    ∀ᵐ ω ∂P, Function.Injective (fun n => walk X n ω) := by
  have hpair : ∀ (m n : ℕ), m < n →
      P {ω | walk X m ω = walk X n ω} = 0 := by
    intro m n hmn
    have hpre : {ω | walk X m ω = walk X n ω} =
        (fun ω => walk X n ω - walk X m ω) ⁻¹' {0} := by
      ext ω
      constructor
      · intro h
        change walk X m ω = walk X n ω at h
        change walk X n ω - walk X m ω = 0
        linarith
      · intro h
        change walk X n ω - walk X m ω = 0 at h
        change walk X m ω = walk X n ω
        linarith
    have hmeas : Measurable (fun ω => walk X n ω - walk X m ω) :=
      (measurable_walk hX_meas n).sub (measurable_walk hX_meas m)
    rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0),
      walk_sub_map_eq hX_meas hX_indep hX_law hmn.le]
    have hv' : ((n - m : ℕ) * v : ℝ≥0) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hmn)) hv
    have : NullSingletonClass (gaussianReal ((n - m : ℕ) * μ) ((n - m : ℕ) * v)) :=
      nullSingletonClass_gaussianReal hv'
    exact measure_singleton 0
  have hnull : P (⋃ (m : ℕ) (n : ℕ) (_ : m < n), {ω | walk X m ω = walk X n ω}) = 0 :=
    measure_iUnion_null fun m => measure_iUnion_null fun n =>
      measure_iUnion_null fun hmn => hpair m n hmn
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hnull
  have hnot : ¬ Function.Injective (fun n => walk X n ω) := hω
  simp only [Function.Injective, not_forall] at hnot
  rcases hnot with ⟨m, n, heq, hne⟩
  simp only [Set.mem_iUnion]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨m, n, hlt, heq⟩
  · exact ⟨n, m, hgt, heq.symm⟩

private lemma walk_nonpos_measure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hμ : 0 < μ) (hv : v ≠ 0)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v)
    {n : ℕ} (hn : 1 ≤ n) :
    P {ω | walk X n ω ≤ 0} ≤
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (√(v : ℝ) / μ) *
        Real.exp (-(μ ^ 2 / (2 * (v : ℝ)))) ^ n) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hnv : ((n : ℝ≥0) * v) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hv
  have hmeas : Measurable (walk X n) := measurable_walk hX_meas n
  have heq : P {ω | walk X n ω ≤ 0} = gaussianReal (n * μ) (n * v) (Set.Iio 0) := by
    change P ((walk X n) ⁻¹' Set.Iic 0) = _
    rw [← Measure.map_apply hmeas measurableSet_Iic,
      walk_map_eq hX_meas hX_indep hX_law n, gaussianReal_Iic_zero_eq_Iio hnv]
  rw [heq, gaussianReal_Iio_zero_eq_stdTail hnv]
  apply ENNReal.ofReal_le_ofReal
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := ((n : ℝ) * μ) / √(((n * v : ℝ≥0) : ℝ))
  have hxpos : 0 < x := by
    dsimp only [x]
    have : 0 < ((n * v : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_mul, NNReal.coe_natCast]
      positivity
    positivity
  have hx_sq : -x ^ 2 / 2 = -((n : ℝ) * (μ ^ 2 / (2 * (v : ℝ)))) := by
    dsimp only [x]
    have hcoe : (((n * v : ℝ≥0) : ℝ)) = (n : ℝ) * (v : ℝ) := by
      rw [NNReal.coe_mul, NNReal.coe_natCast]
    rw [hcoe, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hnpos.ne', hvpos.ne']
  have hx_inv : x⁻¹ ≤ √(v : ℝ) / μ := by
    dsimp only [x]
    have hcoe : (((n * v : ℝ≥0) : ℝ)) = (n : ℝ) * (v : ℝ) := by
      rw [NNReal.coe_mul, NNReal.coe_natCast]
    rw [hcoe, inv_div, Real.sqrt_mul hnpos.le]
    have hsq : √(n : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn1
      nlinarith [Real.sq_sqrt hnpos.le]
    have hmul : √(n : ℝ) * √(v : ℝ) ≤ (n : ℝ) * √(v : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    calc √(n : ℝ) * √(v : ℝ) / ((n : ℝ) * μ)
        ≤ (n : ℝ) * √(v : ℝ) / ((n : ℝ) * μ) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = √(v : ℝ) / μ := by field_simp [hnpos.ne']
  have htail := stdTail_le_inv_mul_exp hxpos
  rw [hx_sq] at htail
  have hexp_pow : Real.exp (-((n : ℝ) * (μ ^ 2 / (2 * (v : ℝ))))) =
      Real.exp (-(μ ^ 2 / (2 * (v : ℝ)))) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_pow] at htail
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  calc (√(2 * Real.pi))⁻¹ * stdTail x
      ≤ (√(2 * Real.pi))⁻¹ * (x⁻¹ * Real.exp (-(μ ^ 2 / (2 * (v : ℝ)))) ^ n) :=
        mul_le_mul_of_nonneg_left htail hc
    _ ≤ (√(2 * Real.pi))⁻¹ * ((√(v : ℝ) / μ) * Real.exp (-(μ ^ 2 / (2 * (v : ℝ)))) ^ n) := by
        gcongr
    _ = (√(2 * Real.pi))⁻¹ * (√(v : ℝ) / μ) * Real.exp (-(μ ^ 2 / (2 * (v : ℝ)))) ^ n := by
        ring

private lemma ae_walk_eventually_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hμ : 0 < μ) (hv : v ≠ 0)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < walk X n ω := by
  let s : ℕ → Set Ω := fun n => {ω | walk X (n + 1) ω ≤ 0}
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set C : ℝ := (√(2 * Real.pi))⁻¹ * (√(v : ℝ) / μ)
  set r : ℝ := Real.exp (-(μ ^ 2 / (2 * (v : ℝ))))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hsum_real : Summable (fun n : ℕ => C * r ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left C
  have hsum_ne_top : (∑' n : ℕ, P (s n)) ≠ ∞ := by
    have hle : ∑' n : ℕ, P (s n) ≤ ∑' n : ℕ, ENNReal.ofReal (C * r ^ (n + 1)) :=
      ENNReal.tsum_le_tsum fun n =>
        walk_nonpos_measure_le hμ hv hX_meas hX_indep hX_law (Nat.succ_le_succ (Nat.zero_le n))
    have hfin : (∑' n : ℕ, ENNReal.ofReal (C * r ^ (n + 1))) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have hbc : P (limsup s atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hbc
  have hnot : ¬ ∀ᶠ n in atTop, 0 < walk X n ω := hω
  simp only [eventually_atTop, not_exists, not_forall, not_lt] at hnot
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  intro N
  rcases hnot (N + 1) with ⟨n, hn, hle⟩
  refine ⟨n - 1, by omega, ?_⟩
  change walk X (n - 1 + 1) ω ≤ 0
  have hn1 : n - 1 + 1 = n := by omega
  rwa [hn1]

/-- Measurable canonical minimizer of `walk X`. -/
private noncomputable def canonicalMin {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  if h : ∃ k : ℕ, ∀ n : ℕ, n ≠ k → walk X k ω < walk X n ω then
    Nat.find h
  else 0

private lemma measurableSet_uniqueMinAt {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (k : ℕ) :
    MeasurableSet {ω : Ω | ∀ n : ℕ, n ≠ k → walk X k ω < walk X n ω} := by
  have heq : {ω : Ω | ∀ n : ℕ, n ≠ k → walk X k ω < walk X n ω} =
      ⋂ n : ℕ, if n = k then Set.univ else {ω | walk X k ω < walk X n ω} := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro h n
      by_cases hnk : n = k
      · simp [hnk]
      · simp [hnk, h n hnk]
    · intro h n hnk
      have hn := h n
      simp [hnk] at hn
      exact hn
  rw [heq]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hnk : n = k
  · simp [hnk]
  · simp only [hnk, ↓reduceIte]
    exact measurableSet_lt (measurable_walk hX k) (measurable_walk hX n)

private lemma measurable_canonicalMin {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (canonicalMin X) := by
  have hsingle : ∀ k : ℕ, MeasurableSet (canonicalMin X ⁻¹' {k}) := by
    intro k
    let A : ℕ → Set Ω := fun j => {ω | ∀ n : ℕ, n ≠ j → walk X j ω < walk X n ω}
    have hA_meas : ∀ j, MeasurableSet (A j) := measurableSet_uniqueMinAt hX
    have hA_disj : ∀ {j₁ j₂ : ℕ} {ω : Ω}, ω ∈ A j₁ → ω ∈ A j₂ → j₁ = j₂ := by
      intro j₁ j₂ ω h1 h2
      by_contra hne
      exact lt_asymm (h1 j₂ (Ne.symm hne)) (h2 j₁ hne)
    by_cases hk : k = 0
    · subst hk
      have hpre : canonicalMin X ⁻¹' {0} = A 0 ∪ (⋃ j : ℕ, A j)ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, canonicalMin, Set.mem_union,
          Set.mem_compl_iff, Set.mem_iUnion]
        split_ifs with h
        · constructor
          · intro h0
            left
            rw [← h0]
            exact Nat.find_spec h
          · rintro (h0 | hnone)
            · exact hA_disj (Nat.find_spec h) h0
            · exact absurd h hnone
        · constructor
          · intro _
            right
            exact h
          · intro _
            rfl
      rw [hpre]
      exact (hA_meas 0).union (MeasurableSet.iUnion hA_meas).compl
    · have hpre : canonicalMin X ⁻¹' {k} = A k := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, canonicalMin]
        split_ifs with h
        · constructor
          · intro hfk
            rw [← hfk]
            exact Nat.find_spec h
          · intro hAk
            exact hA_disj (Nat.find_spec h) hAk
        · constructor
          · intro h0
            exact absurd h0.symm hk
          · intro hAk
            exact absurd ⟨k, hAk⟩ h
      rw [hpre]
      exact hA_meas k
  intro s _
  have hpre : canonicalMin X ⁻¹' s = ⋃ k ∈ s, canonicalMin X ⁻¹' {k} := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ => hsingle k

private lemma ae_isUniqueMinimizer_canonicalMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hμ : 0 < μ) (hv : v ≠ 0)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v) :
    ∀ᵐ ω ∂P, IsUniqueMinimizer X (canonicalMin X) ω := by
  filter_upwards [ae_walk_injective hv hX_meas hX_indep hX_law,
    ae_walk_eventually_pos hμ hv hX_meas hX_indep hX_law] with ω hinj hev
  rw [eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  rcases Finset.exists_min_image (Finset.range (N + 1)) (fun n => walk X n ω) hne with
    ⟨k, _, hk_min⟩
  have hex : ∃ j : ℕ, ∀ n : ℕ, n ≠ j → walk X j ω < walk X n ω := by
    refine ⟨k, fun n hnk => ?_⟩
    by_cases hn : n < N + 1
    · exact lt_of_le_of_ne (hk_min n (Finset.mem_range.mpr hn)) (fun heq => hnk (hinj heq).symm)
    · have hk0 : walk X k ω ≤ 0 := by
        simpa [walk] using hk_min 0 (Finset.mem_range.mpr (Nat.succ_pos N))
      exact lt_of_le_of_lt hk0 (hN n (by omega))
  have hfind : ∀ n : ℕ, n ≠ Nat.find hex → walk X (Nat.find hex) ω < walk X n ω :=
    Nat.find_spec hex
  simpa [IsUniqueMinimizer, canonicalMin, hex] using hfind

private lemma ae_eq_of_isUniqueMinimizer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {t t' : Ω → ℕ}
    (ht : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω)
    (ht' : ∀ᵐ ω ∂P, IsUniqueMinimizer X t' ω) :
    t =ᵐ[P] t' := by
  filter_upwards [ht, ht'] with ω h1 h2
  by_contra hne
  exact lt_asymm (h1 (t' ω) (Ne.symm hne)) (h2 (t ω) hne)

private lemma map_eq_infinitePi_canonicalMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {t : Ω → ℕ} {μ : ℝ} {v : ℝ≥0}
    (hμ : 0 < μ) (hv : v ≠ 0)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v)
    (ht_min : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω) :
    P.map t =
      (Measure.infinitePi (fun _ : ℕ => gaussianReal μ v)).map
        (canonicalMin (fun i (x : ℕ → ℝ) => x i)) := by
  let Φ : Ω → (ℕ → ℝ) := fun ω i => X i ω
  have hΦ_meas : Measurable Φ := measurable_pi_lambda _ hX_meas
  have hΦ_law : P.map Φ = Measure.infinitePi (fun _ : ℕ => gaussianReal μ v) := by
    rw [hX_indep.map_fun_eq_infinitePi_map hX_meas]
    simp_rw [hX_law]
  have hcomp : canonicalMin X = canonicalMin (fun i (x : ℕ → ℝ) => x i) ∘ Φ := by
    ext ω
    rfl
  have hae : t =ᵐ[P] canonicalMin X :=
    ae_eq_of_isUniqueMinimizer ht_min
      (ae_isUniqueMinimizer_canonicalMin hμ hv hX_meas hX_indep hX_law)
  rw [Measure.map_congr hae, hcomp,
    ← Measure.map_map (measurable_canonicalMin fun i => measurable_pi_apply i) hΦ_meas,
    hΦ_law]

/-! ### Part 3: Coupling on `ℕ → Fin 4 → ℝ` and strict separation at `0` -/

private abbrev Ωc : Type := ℕ → Fin 4 → ℝ

private noncomputable def νBlock : Measure (Fin 4 → ℝ) :=
  Measure.infinitePi (fun _ : Fin 4 => gaussianReal 1 1)

private instance : IsProbabilityMeasure νBlock := by
  unfold νBlock
  infer_instance

private noncomputable def νC : Measure Ωc :=
  Measure.infinitePi (fun _ : ℕ => νBlock)

private instance : IsProbabilityMeasure νC := by
  unfold νC
  infer_instance

private def Xc (n : ℕ) (z : Ωc) : ℝ :=
  z (n / 4) ⟨n % 4, Nat.mod_lt n (by omega)⟩

private def Yc (k : ℕ) (z : Ωc) : ℝ :=
  ∑ j : Fin 4, z k j

private lemma measurable_Xc (n : ℕ) : Measurable (Xc n) :=
  (measurable_pi_apply _).comp (measurable_pi_apply _)

private lemma measurable_Yc (k : ℕ) : Measurable (Yc k) :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp (measurable_pi_apply k)

private lemma iIndepFun_Xc : iIndepFun Xc νC := by
  have h := iIndepFun_uncurry_infinitePi (X := fun (_ : ℕ) (_ : Fin 4) => (id : ℝ → ℝ))
    (fun _ _ => gaussianReal 1 1) (fun _ _ => measurable_id)
  let g : ℕ → (i : ℕ) × Fin 4 := fun n => ⟨n / 4, ⟨n % 4, Nat.mod_lt n (by omega)⟩⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h1 : a / 4 = b / 4 := congrArg Sigma.fst hab
    have h2 : a % 4 = b % 4 := by
      have hfin : (⟨a % 4, Nat.mod_lt a (by omega)⟩ : Fin 4) =
          ⟨b % 4, Nat.mod_lt b (by omega)⟩ := by
        simpa [g, h1] using hab
      exact congrArg Fin.val hfin
    omega
  have hpre : iIndepFun (fun n z => (fun (p : (i : ℕ) × Fin 4) (w : Ωc) => w p.1 p.2) (g n) z) νC :=
    h.precomp hg_inj
  exact hpre

private lemma map_Xc (n : ℕ) : νC.map (Xc n) = gaussianReal 1 1 := by
  unfold Xc
  have hev1 : νC.map (fun z : Ωc => z (n / 4)) = νBlock :=
    Measure.infinitePi_map_eval (fun _ : ℕ => νBlock) (n / 4)
  have hev2 : νBlock.map (fun v : Fin 4 → ℝ => v ⟨n % 4, Nat.mod_lt n (by omega)⟩) =
      gaussianReal 1 1 :=
    Measure.infinitePi_map_eval (fun _ : Fin 4 => gaussianReal 1 1) ⟨n % 4, Nat.mod_lt n (by omega)⟩
  rw [← hev2, ← hev1,
    Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _)]
  rfl

private lemma iIndepFun_Yc : iIndepFun Yc νC := by
  have hf : Measurable (fun v : Fin 4 → ℝ => ∑ j : Fin 4, v j) :=
    Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  exact iIndepFun_infinitePi (P := fun _ : ℕ => νBlock) (X := fun _ v => ∑ j : Fin 4, v j)
    (fun _ => hf)

private lemma walk_Yc_eq_walk_Xc (m : ℕ) (z : Ωc) :
    walk Yc m z = walk Xc (4 * m) z := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by ring
    rw [h4, walk, Finset.sum_range_succ, ← walk, ih]
    unfold walk
    rw [Finset.sum_range_add]
    congr 1
    simp only [Yc, Fin.sum_univ_four, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Xc]
    have h0 : (4 * m + 0) / 4 = m ∧ (4 * m + 0) % 4 = 0 := by omega
    have h1 : (4 * m + 1) / 4 = m ∧ (4 * m + 1) % 4 = 1 := by omega
    have h2 : (4 * m + 2) / 4 = m ∧ (4 * m + 2) % 4 = 2 := by omega
    have h3 : (4 * m + 3) / 4 = m ∧ (4 * m + 3) % 4 = 3 := by omega
    have hf0 : (⟨(4 * m + 0) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 0 := Fin.ext h0.2
    have hf1 : (⟨(4 * m + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 1 := Fin.ext h1.2
    have hf2 : (⟨(4 * m + 2) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 2 := Fin.ext h2.2
    have hf3 : (⟨(4 * m + 3) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 3 := Fin.ext h3.2
    simp only [h0.1, h1.1, h2.1, h3.1, hf0, hf1, hf2, hf3]

private lemma map_Yc (k : ℕ) : νC.map (Yc k) = gaussianReal 4 4 := by
  have heq : Yc k = fun z => walk Xc (4 * (k + 1)) z - walk Xc (4 * k) z := by
    ext z
    rw [← walk_Yc_eq_walk_Xc (k + 1) z, ← walk_Yc_eq_walk_Xc k z]
    simp [walk, Finset.sum_range_succ]
  rw [heq, walk_sub_map_eq measurable_Xc iIndepFun_Xc map_Xc (by omega)]
  have hsub : 4 * (k + 1) - 4 * k = 4 := by omega
  rw [hsub]
  norm_num

private lemma walk_pos_all_pos_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hμ : 0 < μ) (hv : v ≠ 0)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v)
    (hbound : (√(2 * Real.pi))⁻¹ * (√(v : ℝ) / μ) *
      (Real.exp (-(μ ^ 2 / (2 * (v : ℝ)))) / (1 - Real.exp (-(μ ^ 2 / (2 * (v : ℝ)))))) < 1) :
    0 < P {ω | ∀ n : ℕ, 1 ≤ n → 0 < walk X n ω} := by
  let E : Set Ω := {ω | ∀ n : ℕ, 1 ≤ n → 0 < walk X n ω}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ n : ℕ, {ω | 0 < walk X (n + 1) ω} := by
      ext ω
      simp only [E, Set.mem_iInter]
      exact ⟨fun h n => h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)),
        fun h n hn => by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
          exact h m⟩
    rw [heq]
    exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_walk hX_meas _)
  have hEc : Eᶜ = ⋃ n : ℕ, {ω | walk X (n + 1) ω ≤ 0} := by
    ext ω
    simp only [E, Set.mem_compl_iff, Set.mem_iUnion]
    change (¬ ∀ n : ℕ, 1 ≤ n → 0 < walk X n ω) ↔ ∃ n : ℕ, walk X (n + 1) ω ≤ 0
    simp only [not_forall, not_lt]
    constructor
    · rintro ⟨n, hn, hle⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      exact ⟨m, hle⟩
    · rintro ⟨m, hle⟩
      exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), hle⟩
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set C : ℝ := (√(2 * Real.pi))⁻¹ * (√(v : ℝ) / μ)
  set r : ℝ := Real.exp (-(μ ^ 2 / (2 * (v : ℝ))))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hEc_le : P Eᶜ ≤ ENNReal.ofReal (C * (r / (1 - r))) := by
    rw [hEc]
    calc P (⋃ n : ℕ, {ω | walk X (n + 1) ω ≤ 0})
        ≤ ∑' n : ℕ, P {ω | walk X (n + 1) ω ≤ 0} := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * r ^ (n + 1)) :=
          ENNReal.tsum_le_tsum fun n =>
            walk_nonpos_measure_le hμ hv hX_meas hX_indep hX_law (Nat.succ_le_succ (Nat.zero_le n))
      _ = ENNReal.ofReal (∑' n : ℕ, C * r ^ (n + 1)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
          exact ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left C
      _ = ENNReal.ofReal (C * (r / (1 - r))) := by
          congr 1
          have hpow : (fun n : ℕ => C * r ^ (n + 1)) = fun n => (C * r) * r ^ n := by
            ext n; ring
          rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
          ring
  have hEc_lt : P Eᶜ < 1 :=
    lt_of_le_of_lt hEc_le (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hbound)
  have hadd : P E + P Eᶜ = 1 := by
    rw [measure_add_measure_compl hE_meas, measure_univ]
  by_contra h0
  simp only [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, zero_add] at hadd
  exact hEc_lt.ne hadd

private lemma bound_one_one_lt_one :
    (√(2 * Real.pi))⁻¹ * (√((1 : ℝ≥0) : ℝ) / (1 : ℝ)) *
      (Real.exp (-((1 : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) /
        (1 - Real.exp (-((1 : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))))) < 1 := by
  have hpi : (2 : ℝ) < √(2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hinv : (√(2 * Real.pi))⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hpi
  have hinv0 : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hehalf : (8 / 5 : ℝ) < Real.exp (1 / 2) := by
    have hsq : ((8 / 5 : ℝ)) ^ 2 < (Real.exp (1 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2)]
  set r : ℝ := Real.exp (-(1 / 2))
  have hr_eq : r = (Real.exp (1 / 2))⁻¹ := Real.exp_neg (1 / 2)
  have hr_lt : r < 5 / 8 := by
    rw [hr_eq]
    have hinv_e := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 8 / 5) hehalf
    have h58 : ((8 / 5 : ℝ))⁻¹ = 5 / 8 := by norm_num
    linarith
  have hr_pos : 0 < r := Real.exp_pos _
  have hratio : r / (1 - r) < 5 / 3 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hratio0 : 0 ≤ r / (1 - r) := div_nonneg hr_pos.le (by linarith)
  have hsimp : -((1 : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) = -(1 / 2) := by norm_num
  rw [hsimp]
  have h1 : √((1 : ℝ≥0) : ℝ) / (1 : ℝ) = 1 := by simp
  rw [h1, mul_one]
  change (√(2 * Real.pi))⁻¹ * (r / (1 - r)) < 1
  nlinarith

private lemma bound_four_four_lt_one :
    (√(2 * Real.pi))⁻¹ * (√((4 : ℝ≥0) : ℝ) / (4 : ℝ)) *
      (Real.exp (-((4 : ℝ) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ)))) /
        (1 - Real.exp (-((4 : ℝ) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ)))))) < 1 := by
  have hpi : (2 : ℝ) < √(2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hinv : (√(2 * Real.pi))⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hpi
  have hinv0 : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    exact this
  have hr_lt : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg]
    have hinv_e := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 4) he2
    have h14 : ((4 : ℝ))⁻¹ = 1 / 4 := by norm_num
    linarith
  have hr_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have hsimp : -((4 : ℝ) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ))) = -2 := by norm_num
  rw [hsimp]
  have h4 : √((4 : ℝ≥0) : ℝ) / (4 : ℝ) = 1 / 2 := by
    have : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [this]
    norm_num
  rw [h4]
  have hratio : Real.exp (-2) / (1 - Real.exp (-2)) < 1 / 3 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hratio0 : 0 ≤ Real.exp (-2) / (1 - Real.exp (-2)) := div_nonneg hr_pos.le (by linarith)
  nlinarith

private lemma coupled_zero_lt :
    νC {z | canonicalMin Xc z = 0} < νC {z | canonicalMin Yc z = 0} := by
  let E₁ : Set Ωc := {z | ∀ n : ℕ, 1 ≤ n → 0 < walk Xc n z}
  let E₂ : Set Ωc := {z | ∀ m : ℕ, 1 ≤ m → 0 < walk Yc m z}
  have hE₁_ae : ({z | canonicalMin Xc z = 0} : Set Ωc) =ᵐ[νC] E₁ := by
    filter_upwards [ae_isUniqueMinimizer_canonicalMin zero_lt_one one_ne_zero
      measurable_Xc iIndepFun_Xc map_Xc] with z hz
    change (canonicalMin Xc z = 0) = (∀ n : ℕ, 1 ≤ n → 0 < walk Xc n z)
    rw [eq_iff_iff]
    constructor
    · intro h0 n hn
      have hlt := hz n (by omega)
      rw [h0] at hlt
      simpa [walk] using hlt
    · intro hpos
      by_contra hne
      have hlt := hz 0 (Ne.symm hne)
      have h0 : 0 < walk Xc (canonicalMin Xc z) z := hpos _ (Nat.one_le_iff_ne_zero.mpr hne)
      have hw0 : walk Xc 0 z = 0 := by simp [walk]
      linarith
  have hE₂_ae : ({z | canonicalMin Yc z = 0} : Set Ωc) =ᵐ[νC] E₂ := by
    filter_upwards [ae_isUniqueMinimizer_canonicalMin (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (4 : ℝ≥0) ≠ 0) measurable_Yc iIndepFun_Yc map_Yc] with z hz
    change (canonicalMin Yc z = 0) = (∀ m : ℕ, 1 ≤ m → 0 < walk Yc m z)
    rw [eq_iff_iff]
    constructor
    · intro h0 m hm
      have hlt := hz m (by omega)
      rw [h0] at hlt
      simpa [walk] using hlt
    · intro hpos
      by_contra hne
      have hlt := hz 0 (Ne.symm hne)
      have h0 : 0 < walk Yc (canonicalMin Yc z) z := hpos _ (Nat.one_le_iff_ne_zero.mpr hne)
      have hw0 : walk Yc 0 z = 0 := by simp [walk]
      linarith
  rw [measure_congr hE₁_ae, measure_congr hE₂_ae]
  have hsub : E₁ ⊆ E₂ := by
    intro z hz m hm
    rw [walk_Yc_eq_walk_Xc]
    exact hz (4 * m) (by omega)
  let A : Set Ωc :=
    {z | z 0 0 ∈ Set.Ioo (-1) 0 ∧ z 0 1 ∈ Set.Ioo 1 2 ∧ z 0 2 ∈ Set.Ioo 1 2 ∧ z 0 3 ∈ Set.Ioo 1 2}
  let shift : Ωc → Ωc := fun z k => z (k + 1)
  let B : Set Ωc := shift ⁻¹' E₂
  have hAB_sub : A ∩ B ⊆ E₂ \ E₁ := by
    intro z ⟨hzA, hzB⟩
    refine ⟨fun m hm => ?_, fun hz1 => ?_⟩
    · have hY0 : 0 < Yc 0 z := by
        simp only [Yc, Fin.sum_univ_four]
        linarith [hzA.1.1, hzA.2.1.1, hzA.2.2.1.1, hzA.2.2.2.1]
      rcases Nat.eq_or_lt_of_le hm with rfl | hgt
      · simpa [walk] using hY0
      · have hm1 : 1 ≤ m - 1 := by omega
        have hB := hzB (m - 1) hm1
        have hshift_eq : walk Yc (m - 1) (shift z) = walk Yc m z - Yc 0 z := by
          have hm' : m = 1 + (m - 1) := by omega
          conv_rhs => rw [hm']
          simp [walk, shift, Yc, Finset.sum_range_add, add_comm]
        linarith
    · have h1 := hz1 1 le_rfl
      have hX0 : walk Xc 1 z = z 0 0 := by
        simp [walk, Xc]
      linarith [hzA.1.2]
  have hE₂_meas : MeasurableSet E₂ := by
    have heq : E₂ = ⋂ m : ℕ, {z | 0 < walk Yc (m + 1) z} := by
      ext z
      simp only [E₂, Set.mem_iInter]
      exact ⟨fun h m => h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)),
        fun h m hm => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
          exact h k⟩
    rw [heq]
    exact MeasurableSet.iInter fun m => measurableSet_lt measurable_const (measurable_walk measurable_Yc _)
  have hE₁_meas : MeasurableSet E₁ := by
    have heq : E₁ = ⋂ n : ℕ, {z | 0 < walk Xc (n + 1) z} := by
      ext z
      simp only [E₁, Set.mem_iInter]
      exact ⟨fun h n => h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)),
        fun h n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
          exact h k⟩
    rw [heq]
    exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_walk measurable_Xc _)
  have hind_AB : IndepSet A B νC := by
    have hi : iIndepFun (fun (k : ℕ) (z : Ωc) => z k) νC :=
      iIndepFun_infinitePi (P := fun _ : ℕ => νBlock) (X := fun _ => id) (fun _ => measurable_id)
    have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
      rw [Set.disjoint_singleton_left]
      simp
    let m0 : MeasurableSpace Ωc :=
      ⨆ i ∈ ({0} : Set ℕ), MeasurableSpace.comap (fun z : Ωc => z i) inferInstance
    let m1 : MeasurableSpace Ωc :=
      ⨆ i ∈ Set.Ici 1, MeasurableSpace.comap (fun z : Ωc => z i) inferInstance
    have hind_m : Indep m0 m1 νC := indep_iSup_of_disjoint
      (m := fun k => MeasurableSpace.comap (fun z : Ωc => z k) inferInstance)
      (fun k => (measurable_pi_apply k).comap_le) hi hdisj
    refine hind_m.indepSet_of_measurableSet ?_ ?_
    · have hA_pre : A = (fun z : Ωc => z 0) ⁻¹'
          {v : Fin 4 → ℝ | v 0 ∈ Set.Ioo (-1) 0 ∧ v 1 ∈ Set.Ioo 1 2 ∧
            v 2 ∈ Set.Ioo 1 2 ∧ v 3 ∈ Set.Ioo 1 2} := rfl
      have hA0 : MeasurableSet[MeasurableSpace.comap (fun z : Ωc => z 0) inferInstance] A := by
        rw [hA_pre]
        refine ⟨_, ?_, rfl⟩
        exact ((measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
          ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter
          ((measurableSet_Ioo.preimage (measurable_pi_apply 2)).inter
          (measurableSet_Ioo.preimage (measurable_pi_apply 3)))))
      have hle0 : MeasurableSpace.comap (fun z : Ωc => z 0) inferInstance ≤ m0 :=
        le_iSup₂_of_le 0 (Set.mem_singleton 0) le_rfl
      exact hle0 A hA0
    · have hshift_meas : @Measurable Ωc Ωc m1 MeasurableSpace.pi shift := by
        refine @measurable_pi_lambda Ωc ℕ (fun _ => Fin 4 → ℝ) m1 (fun _ => inferInstance) shift fun k => ?_
        have hle : MeasurableSpace.comap (fun z : Ωc => z (k + 1)) inferInstance ≤ m1 :=
          le_iSup₂_of_le (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) le_rfl
        exact measurable_iff_comap_le.mpr hle
      exact hE₂_meas.preimage hshift_meas
  have hA_pos : 0 < νC A := by
    let S : Set (Fin 4 → ℝ) := Set.univ.pi ![Set.Ioo (-1) 0, Set.Ioo 1 2, Set.Ioo 1 2, Set.Ioo 1 2]
    have hS_meas : MeasurableSet S :=
      MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
    have hA_eq : A = (fun z : Ωc => z 0) ⁻¹' S := by
      ext z
      simp [A, S, Fin.forall_fin_succ]
    rw [hA_eq, ← Measure.map_apply (measurable_pi_apply 0) hS_meas]
    unfold νC
    rw [Measure.infinitePi_map_eval (fun _ : ℕ => νBlock) 0]
    unfold νBlock
    dsimp only [S]
    rw [Measure.infinitePi_eq_pi, Measure.pi_pi]
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    have hp1 := gaussianReal_Ioo_pos (μ := 1) (v := 1) one_ne_zero (by norm_num : (-1 : ℝ) < 0)
    have hp2 := gaussianReal_Ioo_pos (μ := 1) (v := 1) one_ne_zero (by norm_num : (1 : ℝ) < 2)
    positivity
  have hB_eq : νC B = νC E₂ := by
    have hshift_law : νC.map shift = νC :=
      Measure.map_infinitePi_infinitePi_of_inj (f := fun k : ℕ => k + 1) (add_left_injective 1)
    change νC (shift ⁻¹' E₂) = νC E₂
    rw [← Measure.map_apply (measurable_pi_lambda _ fun k => measurable_pi_apply (k + 1)) hE₂_meas,
      hshift_law]
  have hE₂_pos : 0 < νC E₂ :=
    walk_pos_all_pos_measure (by norm_num) (by norm_num) measurable_Yc iIndepFun_Yc map_Yc
      bound_four_four_lt_one
  have hAB_pos : 0 < νC (A ∩ B) := by
    rw [hind_AB.measure_inter_eq_mul, hB_eq]
    exact ENNReal.mul_pos hA_pos.ne' hE₂_pos.ne'
  have hsum_le : νC E₁ + νC (A ∩ B) ≤ νC E₂ := by
    calc νC E₁ + νC (A ∩ B)
        ≤ νC E₁ + νC (E₂ \ E₁) := by gcongr
      _ = νC (E₁ ∪ (E₂ \ E₁)) := (measure_union disjoint_sdiff_self_right (hE₂_meas.diff hE₁_meas)).symm
      _ = νC E₂ := by rw [Set.union_sdiff_cancel hsub]
  exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top νC E₁) hAB_pos.ne') hsum_le

/-! ### Part 4: Full support of `t₁` and non-degeneracy of `t₂` (no affine rescaling) -/

private lemma canonicalMin_support_pos (k : ℕ) :
    0 < (Measure.infinitePi (fun _ : ℕ => gaussianReal 1 1))
      {x : ℕ → ℝ | canonicalMin (fun i (y : ℕ → ℝ) => y i) x = k} := by
  let μ₁ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 1 1)
  let coord : ℕ → (ℕ → ℝ) → ℝ := fun i x => x i
  have hcoord_meas : ∀ i, Measurable (coord i) := fun i => measurable_pi_apply i
  have hcoord_indep : iIndepFun coord μ₁ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 1 1) (X := fun _ => id)
      (fun _ => measurable_id)
  have hcoord_law : ∀ i, μ₁.map (coord i) = gaussianReal 1 1 :=
    fun i => Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 1 1) i
  let E₁ : Set (ℕ → ℝ) := {x | ∀ n : ℕ, 1 ≤ n → 0 < walk coord n x}
  let shift : (ℕ → ℝ) → (ℕ → ℝ) := fun x j => x (k + j)
  let A : Set (ℕ → ℝ) := ⋂ i ∈ Finset.range k, {x | x i < 0}
  let B : Set (ℕ → ℝ) := shift ⁻¹' E₁
  have hAB_sub : A ∩ B ⊆ {x | ∀ n : ℕ, n ≠ k → walk coord k x < walk coord n x} := by
    intro x ⟨hxA, hxB⟩ n hnk
    simp only [A, Set.mem_iInter, Finset.mem_range] at hxA
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have hdiff : walk coord k x - walk coord n x = ∑ j ∈ Finset.range (k - n), x (n + j) := by
        have hkn : k = n + (k - n) := (Nat.add_sub_of_le hlt.le).symm
        conv_lhs => rw [hkn]
        simp [walk, coord, Finset.sum_range_add]
      have hneg : ∑ j ∈ Finset.range (k - n), x (n + j) < 0 :=
        Finset.sum_neg (fun j hj => hxA (n + j) (by rw [Finset.mem_range] at hj; omega))
          ⟨0, Finset.mem_range.mpr (Nat.sub_pos_of_lt hlt)⟩
      linarith
    · have hdiff : walk coord n x - walk coord k x = walk coord (n - k) (shift x) := by
        have hnk' : n = k + (n - k) := (Nat.add_sub_of_le hgt.le).symm
        conv_lhs => rw [hnk']
        simp [walk, coord, shift, Finset.sum_range_add]
      have hpos : 0 < walk coord (n - k) (shift x) := hxB (n - k) (by omega)
      linarith
  have hE₁_meas : MeasurableSet E₁ := by
    have heq : E₁ = ⋂ n : ℕ, {x | 0 < walk coord (n + 1) x} := by
      ext x
      simp only [E₁, Set.mem_iInter]
      exact ⟨fun h n => h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)),
        fun h n hn => by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
          exact h m⟩
    rw [heq]
    exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_walk hcoord_meas _)
  have hind_AB : IndepSet A B μ₁ := by
    have hdisj : Disjoint (Set.Iio k) (Set.Ici k) := Set.Iio_disjoint_Ici le_rfl
    let m0 : MeasurableSpace (ℕ → ℝ) :=
      ⨆ i ∈ Set.Iio k, MeasurableSpace.comap (coord i) inferInstance
    let m1 : MeasurableSpace (ℕ → ℝ) :=
      ⨆ i ∈ Set.Ici k, MeasurableSpace.comap (coord i) inferInstance
    have hind_m : Indep m0 m1 μ₁ := indep_iSup_of_disjoint
      (m := fun i => MeasurableSpace.comap (coord i) inferInstance)
      (fun i => (hcoord_meas i).comap_le) hcoord_indep hdisj
    refine hind_m.indepSet_of_measurableSet ?_ ?_
    · refine MeasurableSet.biInter (Finset.countable_toSet _) fun i hi => ?_
      have hik : i ∈ Set.Iio k := Finset.mem_range.mp hi
      have hm : MeasurableSet[MeasurableSpace.comap (coord i) inferInstance] {x | x i < 0} :=
        ⟨Set.Iio 0, measurableSet_Iio, rfl⟩
      have hle : MeasurableSpace.comap (coord i) inferInstance ≤ m0 :=
        le_iSup₂_of_le i hik le_rfl
      exact hle _ hm
    · have hshift_meas : @Measurable (ℕ → ℝ) (ℕ → ℝ) m1 MeasurableSpace.pi shift := by
        refine @measurable_pi_lambda (ℕ → ℝ) ℕ (fun _ => ℝ) m1 (fun _ => inferInstance) shift fun j => ?_
        have hle : MeasurableSpace.comap (coord (k + j)) inferInstance ≤ m1 :=
          le_iSup₂_of_le (k + j) (Nat.le_add_right k j) le_rfl
        exact measurable_iff_comap_le.mpr hle
      exact hE₁_meas.preimage hshift_meas
  have hA_pos : 0 < μ₁ A := by
    have hA_pi : A = ((Finset.range k : Finset ℕ) : Set ℕ).pi (fun _ => Set.Iio 0) := by
      ext x
      simp [A]
    rw [hA_pi]
    dsimp only [μ₁]
    rw [Measure.infinitePi_pi (fun _ : ℕ => gaussianReal 1 1) (fun _ _ => measurableSet_Iio)]
    have hp : 0 < gaussianReal 1 1 (Set.Iio 0) := gaussianReal_Iio_pos one_ne_zero
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => hp.ne')
  have hB_eq : μ₁ B = μ₁ E₁ := by
    have hshift_law : μ₁.map shift = μ₁ :=
      Measure.map_infinitePi_infinitePi_of_inj (f := fun j : ℕ => k + j) (add_right_injective k)
    change μ₁ (shift ⁻¹' E₁) = μ₁ E₁
    rw [← Measure.map_apply (measurable_pi_lambda _ fun j => measurable_pi_apply (k + j)) hE₁_meas,
      hshift_law]
  have hE₁_pos : 0 < μ₁ E₁ :=
    walk_pos_all_pos_measure zero_lt_one one_ne_zero hcoord_meas hcoord_indep hcoord_law
      bound_one_one_lt_one
  have hAB_pos : 0 < μ₁ (A ∩ B) := by
    rw [hind_AB.measure_inter_eq_mul, hB_eq]
    exact ENNReal.mul_pos hA_pos.ne' hE₁_pos.ne'
  have hsub_min : A ∩ B ⊆ {x | canonicalMin coord x = k} := by
    intro x hx
    have huniq := hAB_sub hx
    have hex : ∃ j : ℕ, ∀ n : ℕ, n ≠ j → walk coord j x < walk coord n x := ⟨k, huniq⟩
    change canonicalMin coord x = k
    simp only [canonicalMin, dif_pos hex]
    by_contra hne
    exact lt_asymm (Nat.find_spec hex k (Ne.symm hne)) (huniq (Nat.find hex) hne)
  exact lt_of_lt_of_le hAB_pos (measure_mono hsub_min)

private lemma no_affine_rescale {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {t₁ : Ω₁ → ℕ} {t₂ : Ω₂ → ℕ}
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)
    (hlt : P₁ {ω | t₁ ω = 0} < P₂ {ω | t₂ ω = 0})
    (hsupp : ∀ k : ℕ, 0 < P₁ {ω | t₁ ω = k})
    (h2lt1 : P₂ {ω | t₂ ω = 0} < 1) :
    ¬ ∃ a b : ℝ, P₁.map (fun ω => a * (t₁ ω : ℝ) + b) = P₂.map (fun ω => (t₂ ω : ℝ)) := by
  rintro ⟨a, b, hab⟩
  have hm₁ : Measurable (fun ω => a * (t₁ ω : ℝ) + b) :=
    (measurable_const.mul (measurable_from_top.comp ht₁)).add measurable_const
  have hm₂ : Measurable (fun ω => (t₂ ω : ℝ)) := measurable_from_top.comp ht₂
  have hpt : ∀ y : ℝ, P₁ {ω | a * (t₁ ω : ℝ) + b = y} = P₂ {ω | (t₂ ω : ℝ) = y} := by
    intro y
    have h := congrArg (fun M => M {y}) hab
    rw [Measure.map_apply hm₁ (measurableSet_singleton y),
      Measure.map_apply hm₂ (measurableSet_singleton y)] at h
    exact h
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · obtain ⟨k, hk⟩ := exists_nat_gt (b / (-a))
    have hneg : a * (k : ℝ) + b < 0 := by
      have h1 : b < (k : ℝ) * (-a) := (div_lt_iff₀ (by linarith : (0 : ℝ) < -a)).mp hk
      linarith
    have hL : 0 < P₁ {ω | a * (t₁ ω : ℝ) + b = a * (k : ℝ) + b} :=
      lt_of_lt_of_le (hsupp k) (measure_mono fun ω hω => by
        change t₁ ω = k at hω
        change a * (t₁ ω : ℝ) + b = a * (k : ℝ) + b
        rw [hω])
    have hR : P₂ {ω | (t₂ ω : ℝ) = a * (k : ℝ) + b} = 0 := by
      have hemp : {ω | (t₂ ω : ℝ) = a * (k : ℝ) + b} = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hEq
        change (t₂ ω : ℝ) = a * (k : ℝ) + b at hEq
        have : (0 : ℝ) ≤ (t₂ ω : ℝ) := Nat.cast_nonneg _
        linarith
      rw [hemp, measure_empty]
    rw [hpt (a * (k : ℝ) + b), hR] at hL
    exact (lt_irrefl 0) hL
  · have h1 : P₂ {ω | (t₂ ω : ℝ) = b} = 1 := by
      have h := hpt b
      simp at h
      exact h.symm
    by_cases hb : b = 0
    · subst hb
      simp only [Nat.cast_eq_zero] at h1
      exact h2lt1.ne h1
    · have hdisj : Disjoint {ω | (t₂ ω : ℝ) = b} {ω | t₂ ω = 0} := by
        rw [Set.disjoint_left]
        intro ω hωb hω0
        change (t₂ ω : ℝ) = b at hωb
        change t₂ ω = 0 at hω0
        rw [hω0, Nat.cast_zero] at hωb
        exact hb hωb.symm
      have hsum : P₂ {ω | (t₂ ω : ℝ) = b} + P₂ {ω | t₂ ω = 0} ≤ 1 := by
        have h0_meas : MeasurableSet {ω | t₂ ω = 0} := ht₂ (measurableSet_singleton 0)
        rw [← measure_union hdisj h0_meas]
        exact prob_le_one
      have h0pos : 0 < P₂ {ω | t₂ ω = 0} := lt_of_le_of_lt bot_le hlt
      rw [h1] at hsum
      have : (1 : ℝ≥0∞) < 1 + P₂ {ω | t₂ ω = 0} := ENNReal.lt_add_right ENNReal.one_ne_top h0pos.ne'
      exact not_lt_of_ge hsum this
  · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hL : 0 < P₁ {ω | a * (t₁ ω : ℝ) + b = b} :=
        lt_of_lt_of_le (hsupp 0) (measure_mono fun ω hω => by
          change t₁ ω = 0 at hω
          change a * (t₁ ω : ℝ) + b = b
          simp [hω])
      have hR : P₂ {ω | (t₂ ω : ℝ) = b} = 0 := by
        have hemp : {ω | (t₂ ω : ℝ) = b} = ∅ := by
          ext ω
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hEq
          change (t₂ ω : ℝ) = b at hEq
          have : (0 : ℝ) ≤ (t₂ ω : ℝ) := Nat.cast_nonneg _
          linarith
        rw [hemp, measure_empty]
      rw [hpt b, hR] at hL
      exact (lt_irrefl 0) hL
    · have h0 := hpt 0
      have hL : {ω | a * (t₁ ω : ℝ) + 0 = 0} = {ω | t₁ ω = 0} := by
        ext ω
        simp [ha_pos.ne']
      have hR : {ω | (t₂ ω : ℝ) = 0} = {ω | t₂ ω = 0} := by
        ext ω
        simp
      rw [hL, hR] at h0
      exact hlt.ne h0
    · have h0 := hpt 0
      have hL : P₁ {ω | a * (t₁ ω : ℝ) + b = 0} = 0 := by
        have hemp : {ω | a * (t₁ ω : ℝ) + b = 0} = ∅ := by
          ext ω
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hEq
          change a * (t₁ ω : ℝ) + b = 0 at hEq
          have : (0 : ℝ) ≤ a * (t₁ ω : ℝ) := mul_nonneg ha_pos.le (Nat.cast_nonneg _)
          linarith
        rw [hemp, measure_empty]
      have hR : {ω | (t₂ ω : ℝ) = 0} = {ω | t₂ ω = 0} := by
        ext ω
        simp
      rw [hL, hR] at h0
      have h0pos : 0 < P₂ {ω | t₂ ω = 0} := lt_of_le_of_lt bot_le hlt
      exact h0pos.ne h0

/-! ### Part 5: Integrability and `4 * E[t₂] < E[t₁]` -/

private lemma lintegral_natCast_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Ω → ℕ} (ht : Measurable t) :
    ∫⁻ ω, (t ω : ℝ≥0∞) ∂P = ∑' n : ℕ, (n : ℝ≥0∞) * P {ω | t ω = n} := by
  have hfun : (fun ω => (t ω : ℝ≥0∞)) =
      fun ω => ∑' n : ℕ, Set.indicator (t ⁻¹' {n}) (fun _ => (n : ℝ≥0∞)) ω := by
    ext ω
    rw [tsum_eq_single (t ω)]
    · simp
    · intro n hn
      simp [Set.indicator, Ne.symm hn]
  rw [hfun, lintegral_tsum fun n => (measurable_const.indicator (ht (measurableSet_singleton n))).aemeasurable]
  congr 1
  ext n
  rw [lintegral_indicator_const (ht (measurableSet_singleton n))]
  rfl

private lemma integrable_minimizer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {t : Ω → ℕ} {μ : ℝ} {v : ℝ≥0}
    (hμ : 0 < μ) (hv : v ≠ 0)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = gaussianReal μ v)
    (ht_meas : Measurable t)
    (ht_min : ∀ᵐ ω ∂P, IsUniqueMinimizer X t ω) :
    Integrable (fun ω => (t ω : ℝ)) P := by
  refine ⟨(measurable_from_top.comp ht_meas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun ω => ‖(t ω : ℝ)‖ₑ) = fun ω => (t ω : ℝ≥0∞) := by
    ext ω
    simp
  rw [hnorm, lintegral_natCast_eq_tsum ht_meas]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set C : ℝ := (√(2 * Real.pi))⁻¹ * (√(v : ℝ) / μ)
  set r : ℝ := Real.exp (-(μ ^ 2 / (2 * (v : ℝ))))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hsum : Summable (fun n : ℕ => (n : ℝ) * (C * r ^ n)) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg hr0]; exact hr1)).summable
    have h2 : (fun n : ℕ => (n : ℝ) * (C * r ^ n)) = fun (n : ℕ) => C * ((n : ℝ) * r ^ n) := by
      ext n; ring
    rw [h2]
    exact h1.mul_left C
  have hterm : ∀ n : ℕ, (n : ℝ≥0∞) * P {ω | t ω = n} ≤ ENNReal.ofReal ((n : ℝ) * (C * r ^ n)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsub : P {ω | t ω = n} ≤ P {ω | walk X n ω ≤ 0} := by
        refine measure_mono_ae ?_
        filter_upwards [ht_min] with ω hω htn
        change t ω = n at htn
        change walk X n ω ≤ 0
        have hlt := hω 0 (by omega)
        rw [htn] at hlt
        have hw0 : walk X 0 ω = 0 := by simp [walk]
        linarith
      have hle := hsub.trans (walk_nonpos_measure_le hμ hv hX_meas hX_indep hX_law hn)
      calc (n : ℝ≥0∞) * P {ω | t ω = n}
          ≤ (n : ℝ≥0∞) * ENNReal.ofReal (C * r ^ n) := by gcongr
        _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (C * r ^ n) := by simp
        _ = ENNReal.ofReal ((n : ℝ) * (C * r ^ n)) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg n)).symm
  calc ∑' n : ℕ, (n : ℝ≥0∞) * P {ω | t ω = n}
      ≤ ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * (C * r ^ n)) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, (n : ℝ) * (C * r ^ n)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

private lemma integral_t1_ge {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {X : ℕ → Ω₁ → ℝ} {t₁ : Ω₁ → ℕ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P₁.map (X i) = gaussianReal 1 1)
    (ht₁_min : ∀ᵐ ω ∂P₁, IsUniqueMinimizer X t₁ ω)
    (ht₁_int : Integrable (fun ω => (t₁ ω : ℝ)) P₁) :
    (√(2 * Real.pi))⁻¹ * ((1 / 2 : ℝ) * Real.exp (-(1 / 2))) ≤ ∫ ω, (t₁ ω : ℝ) ∂P₁ := by
  let S : Set Ω₁ := {ω | X 0 ω < 0}
  have hS_meas : MeasurableSet S := measurableSet_lt (hX_meas 0) measurable_const
  have hind_le : Set.indicator S (fun _ => (1 : ℝ)) ≤ᵐ[P₁] fun ω => (t₁ ω : ℝ) := by
    filter_upwards [ht₁_min] with ω hω
    by_cases hS : ω ∈ S
    · rw [Set.indicator_of_mem hS]
      have hne : t₁ ω ≠ 0 := by
        intro h0
        have hlt := hω 1 (by omega)
        rw [h0] at hlt
        simp only [walk, Finset.range_zero, Finset.sum_empty, Finset.range_one,
          Finset.sum_singleton] at hlt
        change X 0 ω < 0 at hS
        linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    · rw [Set.indicator_of_notMem hS]
      exact Nat.cast_nonneg _
  have hint_ind : Integrable (Set.indicator S (fun _ => (1 : ℝ))) P₁ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have h1 : (P₁ S).toReal ≤ ∫ ω, (t₁ ω : ℝ) ∂P₁ := by
    have hmono := integral_mono_ae hint_ind ht₁_int hind_le
    rwa [integral_indicator_const _ hS_meas, smul_eq_mul, mul_one, Measure.real_def] at hmono
  have hS_eq : P₁ S = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * stdTail 1) := by
    have hpre : S = X 0 ⁻¹' Set.Iio 0 := rfl
    rw [hpre, ← Measure.map_apply (hX_meas 0) measurableSet_Iio, hX_law 0,
      gaussianReal_Iio_zero_eq_stdTail one_ne_zero]
    simp
  rw [hS_eq, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (stdTail_nonneg 1))] at h1
  calc (√(2 * Real.pi))⁻¹ * ((1 / 2 : ℝ) * Real.exp (-(1 / 2)))
      ≤ (√(2 * Real.pi))⁻¹ * stdTail 1 :=
        mul_le_mul_of_nonneg_left le_stdTail_one (by positivity)
    _ ≤ ∫ ω, (t₁ ω : ℝ) ∂P₁ := h1

private lemma integral_t2_le {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {Y : ℕ → Ω₂ → ℝ} {t₂ : Ω₂ → ℕ}
    (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P₂)
    (hY_law : ∀ i, P₂.map (Y i) = gaussianReal 4 4)
    (ht₂_meas : Measurable t₂)
    (ht₂_min : ∀ᵐ ω ∂P₂, IsUniqueMinimizer Y t₂ ω) :
    ∫ ω, (t₂ ω : ℝ) ∂P₂ ≤
      (√(2 * Real.pi))⁻¹ *
        ((3 / 7 : ℝ) * Real.exp (-2) +
          (5 / 14 : ℝ) * (Real.exp (-2) ^ 2 * (2 - Real.exp (-2)) / (1 - Real.exp (-2)) ^ 2)) := by
  set r : ℝ := Real.exp (-2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hnorm_r : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hint_eq : ∫ ω, (t₂ ω : ℝ) ∂P₂ = (∫⁻ ω, (t₂ ω : ℝ≥0∞) ∂P₂).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
      (measurable_from_top.comp ht₂_meas).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun ω => ENNReal.ofReal_natCast (t₂ ω)
  rw [hint_eq, lintegral_natCast_eq_tsum ht₂_meas]
  let c : ℝ := (√(2 * Real.pi))⁻¹
  have hc0 : 0 ≤ c := by positivity
  let b : ℕ → ℝ := fun n =>
    if n = 0 then 0 else if n = 1 then c * ((3 / 7 : ℝ) * r) else c * ((5 / 14 : ℝ) * ((n : ℝ) * r ^ n))
  have hb_nonneg : ∀ n, 0 ≤ b n := by
    intro n
    dsimp only [b]
    split_ifs <;> positivity
  have hterm : ∀ n : ℕ, (n : ℝ≥0∞) * P₂ {ω | t₂ ω = n} ≤ ENNReal.ofReal (b n) := by
    intro n
    rcases n with _ | _ | n
    · simp [b]
    · have hsub : P₂ {ω | t₂ ω = 1} ≤ P₂ {ω | walk Y 1 ω < 0} := by
        refine measure_mono_ae ?_
        filter_upwards [ht₂_min] with ω hω ht1
        change t₂ ω = 1 at ht1
        change walk Y 1 ω < 0
        have hlt := hω 0 (by omega)
        rw [ht1] at hlt
        have hw0 : walk Y 0 ω = 0 := by simp [walk]
        linarith
      have hlaw : P₂ {ω | walk Y 1 ω < 0} = ENNReal.ofReal (c * stdTail 2) := by
        change P₂ ((walk Y 1) ⁻¹' Set.Iio 0) = _
        rw [← Measure.map_apply (measurable_walk hY_meas 1) measurableSet_Iio,
          walk_map_eq hY_meas hY_indep hY_law 1]
        simp only [Nat.cast_one, one_mul]
        rw [gaussianReal_Iio_zero_eq_stdTail (by norm_num : (4 : ℝ≥0) ≠ 0)]
        have harg : (4 : ℝ) / √((4 : ℝ≥0) : ℝ) = 2 := by
          have : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          simp [this]
          norm_num
        rw [harg]
      calc ((1 : ℕ) : ℝ≥0∞) * P₂ {ω | t₂ ω = 1}
          = P₂ {ω | t₂ ω = 1} := by simp
        _ ≤ ENNReal.ofReal (c * stdTail 2) := hsub.trans (le_of_eq hlaw)
        _ ≤ ENNReal.ofReal (b 1) := by
            dsimp only [b]
            simp only [one_ne_zero, ↓reduceIte]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left stdTail_two_le hc0)
    · set m : ℕ := n + 2
      have hm2 : 2 ≤ m := by omega
      have hsub : P₂ {ω | t₂ ω = m} ≤ P₂ {ω | walk Y m ω < 0} := by
        refine measure_mono_ae ?_
        filter_upwards [ht₂_min] with ω hω htm
        change t₂ ω = m at htm
        change walk Y m ω < 0
        have hlt := hω 0 (by omega)
        rw [htm] at hlt
        have hw0 : walk Y 0 ω = 0 := by simp [walk]
        linarith
      have hmv : ((m : ℝ≥0) * 4) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
      have hlaw : P₂ {ω | walk Y m ω < 0} = ENNReal.ofReal (c * stdTail (2 * √(m : ℝ))) := by
        change P₂ ((walk Y m) ⁻¹' Set.Iio 0) = _
        rw [← Measure.map_apply (measurable_walk hY_meas m) measurableSet_Iio,
          walk_map_eq hY_meas hY_indep hY_law m,
          gaussianReal_Iio_zero_eq_stdTail hmv]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have harg : (m : ℝ) * 4 / √(((m * 4 : ℝ≥0) : ℝ)) = 2 * √(m : ℝ) := by
          have hcoe : (((m * 4 : ℝ≥0) : ℝ)) = (m : ℝ) * 4 := by
            rw [NNReal.coe_mul, NNReal.coe_natCast]; norm_num
          have h4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hcoe, Real.sqrt_mul hmpos.le, h4]
          have hsq : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hmpos).ne'
          field_simp [hsq]
          rw [Real.sq_sqrt hmpos.le]
          ring
        rw [harg]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h2m_pos : 0 < 2 * √(m : ℝ) := by positivity
      have hinv_le : (2 * √(m : ℝ))⁻¹ ≤ 5 / 14 := by
        have hge : (14 / 5 : ℝ) ≤ 2 * √(m : ℝ) := by
          have hsq : ((14 / 5 : ℝ)) ^ 2 ≤ (2 * √(m : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hmpos.le]
            have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            linarith
          nlinarith
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 14 / 5) hge
        have h514 : ((14 / 5 : ℝ))⁻¹ = 5 / 14 := by norm_num
        linarith
      have hexp_eq : Real.exp (-(2 * √(m : ℝ)) ^ 2 / 2) = r ^ m := by
        rw [mul_pow, Real.sq_sqrt hmpos.le, ← Real.exp_nat_mul]
        congr 1
        ring
      have htail : stdTail (2 * √(m : ℝ)) ≤ (5 / 14 : ℝ) * r ^ m := by
        calc stdTail (2 * √(m : ℝ))
            ≤ (2 * √(m : ℝ))⁻¹ * Real.exp (-(2 * √(m : ℝ)) ^ 2 / 2) :=
              stdTail_le_inv_mul_exp h2m_pos
          _ = (2 * √(m : ℝ))⁻¹ * r ^ m := by rw [hexp_eq]
          _ ≤ (5 / 14 : ℝ) * r ^ m := by gcongr
      have hsub_law : P₂ {ω | t₂ ω = m} ≤ ENNReal.ofReal (c * stdTail (2 * √(m : ℝ))) :=
        hsub.trans (le_of_eq hlaw)
      calc (m : ℝ≥0∞) * P₂ {ω | t₂ ω = m}
          ≤ (m : ℝ≥0∞) * ENNReal.ofReal (c * stdTail (2 * √(m : ℝ))) := by gcongr
        _ = ENNReal.ofReal ((m : ℝ) * (c * stdTail (2 * √(m : ℝ)))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        _ ≤ ENNReal.ofReal (b m) := by
            apply ENNReal.ofReal_le_ofReal
            dsimp only [b]
            have hne0 : m ≠ 0 := by omega
            have hne1 : m ≠ 1 := by omega
            simp only [hne0, hne1, ↓reduceIte]
            have : (m : ℝ) * (c * stdTail (2 * √(m : ℝ))) ≤ (m : ℝ) * (c * ((5 / 14 : ℝ) * r ^ m)) := by
              gcongr
            linarith
  have hgeom_sum : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm_r
  let b_tail : ℕ → ℝ := fun n => c * ((5 / 14 : ℝ) * ((n : ℝ) * r ^ n))
  have hbt_hasSum : HasSum b_tail (c * ((5 / 14 : ℝ) * (r / (1 - r) ^ 2))) :=
    (hgeom_sum.mul_left (5 / 14 : ℝ)).mul_left c
  have hb_eq : ∀ n : ℕ, b n = b_tail n +
      (if n = 1 then c * ((3 / 7 : ℝ) * r) - b_tail 1 else 0) := by
    intro n
    rcases n with _ | _ | n
    · simp [b, b_tail]
    · simp [b, b_tail]
    · simp [b, b_tail]
  have hb_hasSum : HasSum b
      (c * ((3 / 7 : ℝ) * r + (5 / 14 : ℝ) * (r ^ 2 * (2 - r) / (1 - r) ^ 2))) := by
    have hdelta : HasSum (fun n : ℕ => if n = 1 then c * ((3 / 7 : ℝ) * r) - b_tail 1 else 0)
        (c * ((3 / 7 : ℝ) * r) - b_tail 1) := hasSum_ite_eq 1 _
    have hsum' := hbt_hasSum.add hdelta
    have hfn : (fun n => b_tail n + (if n = 1 then c * ((3 / 7 : ℝ) * r) - b_tail 1 else 0)) = b :=
      funext fun n => (hb_eq n).symm
    rw [hfn] at hsum'
    convert hsum' using 1
    dsimp only [b_tail]
    have h1r : (1 - r) ≠ 0 := by linarith
    field_simp [h1r]
    ring
  have hle_enn : ∑' n : ℕ, (n : ℝ≥0∞) * P₂ {ω | t₂ ω = n} ≤
      ENNReal.ofReal (c * ((3 / 7 : ℝ) * r + (5 / 14 : ℝ) * (r ^ 2 * (2 - r) / (1 - r) ^ 2))) := by
    calc ∑' n : ℕ, (n : ℝ≥0∞) * P₂ {ω | t₂ ω = n}
        ≤ ∑' n : ℕ, ENNReal.ofReal (b n) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' n : ℕ, b n) :=
          (ENNReal.ofReal_tsum_of_nonneg hb_nonneg hb_hasSum.summable).symm
      _ = ENNReal.ofReal (c * ((3 / 7 : ℝ) * r + (5 / 14 : ℝ) * (r ^ 2 * (2 - r) / (1 - r) ^ 2))) := by
          rw [hb_hasSum.tsum_eq]
  have hrhs_nonneg : 0 ≤ c * ((3 / 7 : ℝ) * r + (5 / 14 : ℝ) * (r ^ 2 * (2 - r) / (1 - r) ^ 2)) := by
    have : 0 ≤ 2 - r := by linarith
    positivity
  calc (∑' n : ℕ, (n : ℝ≥0∞) * P₂ {ω | t₂ ω = n}).toReal
      ≤ (ENNReal.ofReal (c * ((3 / 7 : ℝ) * r +
          (5 / 14 : ℝ) * (r ^ 2 * (2 - r) / (1 - r) ^ 2)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = c * ((3 / 7 : ℝ) * r + (5 / 14 : ℝ) * (r ^ 2 * (2 - r) / (1 - r) ^ 2)) :=
        ENNReal.toReal_ofReal hrhs_nonneg

private lemma numeric_exp_ineq :
    4 * ((3 / 7 : ℝ) * Real.exp (-2) +
      (5 / 14 : ℝ) * (Real.exp (-2) ^ 2 * (2 - Real.exp (-2)) / (1 - Real.exp (-2)) ^ 2)) <
      (1 / 2 : ℝ) * Real.exp (-(1 / 2)) := by
  set r : ℝ := Real.exp (-2)
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (73 / 10 : ℝ) < Real.exp 2 := by
    have h1 : (73 / 10 : ℝ) < (2.718 : ℝ) ^ 2 := by norm_num
    have h2 : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have hr_lt : r < 10 / 73 := by
    dsimp only [r]
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 73 / 10) he2
    have h10 : ((73 / 10 : ℝ))⁻¹ = 10 / 73 := by norm_num
    linarith
  have hr_pos : 0 < r := Real.exp_pos _
  have he32 : (4.48 : ℝ) < Real.exp (3 / 2) := by
    have h1 : (4.48 : ℝ) ^ 2 < (2.718 : ℝ) ^ 3 := by norm_num
    have h2 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
      have : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      nlinarith
    have h3 : (Real.exp 1) ^ 3 = (Real.exp (3 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h3] at h2
    nlinarith [Real.exp_pos (3 / 2)]
  have hfrac : r * (2 - r) / (1 - r) ^ 2 < (10 / 73 : ℝ) * (2 - 10 / 73) / (1 - 10 / 73) ^ 2 := by
    have h1r : (1 - r) ≠ 0 := by linarith
    have hrew1 : r * (2 - r) / (1 - r) ^ 2 = ((1 - r) ^ 2)⁻¹ - 1 := by
      field_simp [h1r]
      ring
    have hrew2 : (10 / 73 : ℝ) * (2 - 10 / 73) / (1 - 10 / 73) ^ 2 =
        ((1 - (10 / 73 : ℝ)) ^ 2)⁻¹ - 1 := by
      norm_num
    rw [hrew1, hrew2]
    have hsq : (1 - (10 / 73 : ℝ)) ^ 2 < (1 - r) ^ 2 := by nlinarith
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (1 - (10 / 73 : ℝ)) ^ 2) hsq
    linarith
  have hmain_scaled :
      4 * ((3 / 7 : ℝ) + (5 / 14 : ℝ) * (r * (2 - r) / (1 - r) ^ 2)) <
        (1 / 2 : ℝ) * Real.exp (3 / 2) := by
    have hnum : 4 * ((3 / 7 : ℝ) + (5 / 14 : ℝ) * ((10 / 73 : ℝ) * (2 - 10 / 73) / (1 - 10 / 73) ^ 2)) <
        (1 / 2 : ℝ) * 4.48 := by
      norm_num
    nlinarith
  have hexp_split : Real.exp (-(1 / 2)) = Real.exp (3 / 2) * r := by
    dsimp only [r]
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [hexp_split]
  have hlhs_eq :
      4 * ((3 / 7 : ℝ) * r + (5 / 14 : ℝ) * (r ^ 2 * (2 - r) / (1 - r) ^ 2)) =
        (4 * ((3 / 7 : ℝ) + (5 / 14 : ℝ) * (r * (2 - r) / (1 - r) ^ 2))) * r := by
    ring
  rw [hlhs_eq]
  nlinarith

/-! ### Part 6: Assembly of `OMA.solution` -/

private theorem main_proof : type_of% @OMA.S_mo_269849.main := by
  intro Ω₁ Ω₂ _ _ P₁ P₂ _ _ X Y hX_meas hX_indep hX_law hY_meas hY_indep hY_law
  refine ⟨⟨canonicalMin X, measurable_canonicalMin hX_meas,
      ae_isUniqueMinimizer_canonicalMin zero_lt_one one_ne_zero hX_meas hX_indep hX_law⟩,
    ⟨canonicalMin Y, measurable_canonicalMin hY_meas,
      ae_isUniqueMinimizer_canonicalMin (by norm_num) (by norm_num) hY_meas hY_indep hY_law⟩, ?_⟩
  intro t₁ t₂ ht₁_meas ht₁_min ht₂_meas ht₂_min
  have hlaw₁ : P₁.map t₁ = νC.map (canonicalMin Xc) := by
    rw [map_eq_infinitePi_canonicalMin zero_lt_one one_ne_zero hX_meas hX_indep hX_law ht₁_min,
      ← map_eq_infinitePi_canonicalMin zero_lt_one one_ne_zero measurable_Xc iIndepFun_Xc map_Xc
        (ae_isUniqueMinimizer_canonicalMin zero_lt_one one_ne_zero measurable_Xc iIndepFun_Xc map_Xc)]
  have hlaw₂ : P₂.map t₂ = νC.map (canonicalMin Yc) := by
    rw [map_eq_infinitePi_canonicalMin (by norm_num) (by norm_num) hY_meas hY_indep hY_law ht₂_min,
      ← map_eq_infinitePi_canonicalMin (by norm_num) (by norm_num) measurable_Yc iIndepFun_Yc map_Yc
        (ae_isUniqueMinimizer_canonicalMin (by norm_num) (by norm_num) measurable_Yc iIndepFun_Yc map_Yc)]
  have h0₁ : P₁ {ω | t₁ ω = 0} = νC {z | canonicalMin Xc z = 0} := by
    have h := congrArg (fun M => M {0}) hlaw₁
    rw [Measure.map_apply ht₁_meas (measurableSet_singleton 0),
      Measure.map_apply (measurable_canonicalMin measurable_Xc) (measurableSet_singleton 0)] at h
    exact h
  have h0₂ : P₂ {ω | t₂ ω = 0} = νC {z | canonicalMin Yc z = 0} := by
    have h := congrArg (fun M => M {0}) hlaw₂
    rw [Measure.map_apply ht₂_meas (measurableSet_singleton 0),
      Measure.map_apply (measurable_canonicalMin measurable_Yc) (measurableSet_singleton 0)] at h
    exact h
  have hlt_zero : P₁ {ω | t₁ ω = 0} < P₂ {ω | t₂ ω = 0} := by
    rw [h0₁, h0₂]
    exact coupled_zero_lt
  have hsupp : ∀ k : ℕ, 0 < P₁ {ω | t₁ ω = k} := by
    intro k
    have h := congrArg (fun M => M {k})
      (map_eq_infinitePi_canonicalMin zero_lt_one one_ne_zero hX_meas hX_indep hX_law ht₁_min)
    rw [Measure.map_apply ht₁_meas (measurableSet_singleton k),
      Measure.map_apply (measurable_canonicalMin fun i => measurable_pi_apply i)
        (measurableSet_singleton k)] at h
    change 0 < P₁ (t₁ ⁻¹' {k})
    rw [h]
    exact canonicalMin_support_pos k
  have h2lt1 : P₂ {ω | t₂ ω = 0} < 1 := by
    have hdisj : Disjoint {ω | t₂ ω = 0} {ω | Y 0 ω < 0 ∧ IsUniqueMinimizer Y t₂ ω} := by
      rw [Set.disjoint_left]
      intro ω h0 ⟨hY0, hmin⟩
      change t₂ ω = 0 at h0
      have hlt := hmin 1 (by omega)
      rw [h0] at hlt
      simp only [walk, Finset.range_zero, Finset.sum_empty, Finset.range_one,
        Finset.sum_singleton] at hlt
      linarith
    have hY0_pos : 0 < P₂ {ω | Y 0 ω < 0} := by
      change 0 < P₂ (Y 0 ⁻¹' Set.Iio 0)
      rw [← Measure.map_apply (hY_meas 0) measurableSet_Iio, hY_law 0]
      exact gaussianReal_Iio_pos (by norm_num)
    have hsub_ae : ({ω | Y 0 ω < 0} : Set Ω₂) =ᵐ[P₂]
        {ω | Y 0 ω < 0 ∧ IsUniqueMinimizer Y t₂ ω} := by
      filter_upwards [ht₂_min] with ω hω
      change (Y 0 ω < 0) = (Y 0 ω < 0 ∧ IsUniqueMinimizer Y t₂ ω)
      rw [eq_iff_iff]
      exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
    have hcompl_pos : 0 < P₂ ({ω | t₂ ω = 0}ᶜ) := by
      have hle : P₂ {ω | Y 0 ω < 0 ∧ IsUniqueMinimizer Y t₂ ω} ≤ P₂ ({ω | t₂ ω = 0}ᶜ) :=
        measure_mono fun ω hω h0 => Set.disjoint_left.mp hdisj h0 hω
      rw [← measure_congr hsub_ae] at hle
      exact lt_of_lt_of_le hY0_pos hle
    have hadd : P₂ {ω | t₂ ω = 0} + P₂ ({ω | t₂ ω = 0}ᶜ) = 1 := by
      change P₂ (t₂ ⁻¹' {0}) + P₂ ((t₂ ⁻¹' {0})ᶜ) = 1
      rw [measure_add_measure_compl (ht₂_meas (measurableSet_singleton 0)), measure_univ]
    rw [← hadd]
    exact ENNReal.lt_add_right (measure_ne_top P₂ _) hcompl_pos.ne'
  have hno_aff := no_affine_rescale ht₁_meas ht₂_meas hlt_zero hsupp h2lt1
  have hint₁ := integrable_minimizer zero_lt_one one_ne_zero hX_meas hX_indep hX_law ht₁_meas ht₁_min
  have hint₂ := integrable_minimizer (by norm_num) (by norm_num) hY_meas hY_indep hY_law ht₂_meas ht₂_min
  have hexp_lt : 4 * ∫ ω, (t₂ ω : ℝ) ∂P₂ < ∫ ω, (t₁ ω : ℝ) ∂P₁ := by
    have hge := integral_t1_ge hX_meas hX_law ht₁_min hint₁
    have hle := integral_t2_le hY_meas hY_indep hY_law ht₂_meas ht₂_min
    have hcpos : (0 : ℝ) < (√(2 * Real.pi))⁻¹ := by positivity
    have hstrict := mul_lt_mul_of_pos_left numeric_exp_ineq hcpos
    linarith
  exact ⟨hlt_zero, hno_aff, hint₁, hint₂, hexp_lt⟩

end OMA.P_mo_269849

theorem OMA.solution : type_of% @OMA.S_mo_269849.main := OMA.P_mo_269849.main_proof
