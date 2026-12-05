import OMAStatements.S_mo_233462

open OMA.S_mo_233462
open MeasureTheory Filter Set Real
open scoped Topology

private noncomputable abbrev Leb2 : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

private theorem measurable_kernel (H K : ℝ) : Measurable (kernel H K) := by
  unfold kernel
  fun_prop

private theorem kernel_nonneg (H K : ℝ) (p : ℝ × ℝ) : 0 ≤ kernel H K p :=
  abs_nonneg _

private theorem kernel_bound (H K : ℝ) (hH₀ : 0 < H) (hH₁ : H < 1) (hK : K < 1)
    (hHK : 1 < 2*H*K) (p : ℝ × ℝ) (hu : 0 ≤ p.1) (hv : 0 ≤ p.2)
    (hne : p.1 ≠ p.2) :
    kernel H K p ≤ (2*H*K) * |p.1-p.2|^(2*H*K-2) := by
  have h2H : 1 < 2*H := by nlinarith [mul_pos hH₀ (sub_pos.mpr hK)]
  have hα : 2*H*K-2 < 0 := by nlinarith [mul_pos hH₀ (sub_pos.mpr hK)]
  let m := max p.1 p.2
  have hdiff : 0 < |p.1-p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hum : p.1 ≤ m := le_max_left _ _
  have hvm : p.2 ≤ m := le_max_right _ _
  have hdm : |p.1-p.2| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm := hdiff.trans_le hdm
  have hprod : p.1*p.2 ≤ m^2 := by
    rw [pow_two]
    exact mul_le_mul hum hvm hv hm.le
  have hsum : m^(2*H) ≤ p.1^(2*H)+p.2^(2*H) := by
    dsimp [m]
    rcases le_total p.1 p.2 with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hu _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hv _)
  have hbound :
      (p.1*p.2)^(2*H-1) * (p.1^(2*H)+p.2^(2*H))^(K-2) ≤ |p.1-p.2|^(2*H*K-2) := by
    calc
      _ ≤ (m^2)^(2*H-1) * (m^(2*H))^(K-2) := by
        exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg hu hv) hprod (by linarith))
          (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hm _) hsum (by linarith))
          (by positivity) (by positivity)
      _ = m^(2*H*K-2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hm.le, ← Real.rpow_mul hm.le, ← Real.rpow_add hm]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hdiff hdm hα.le
  unfold kernel
  rw [abs_of_nonneg (by positivity)]
  linarith

private noncomputable def decay (θ a : ℝ) (x : ℝ) : ℝ :=
  |x|^a * exp (-(θ/2)*|x|)

private noncomputable def halfExp (θ : ℝ) : ℝ → ℝ :=
  (Ici (0 : ℝ)).indicator (fun x => exp (-(θ/2) * x))

private noncomputable def major (θ a : ℝ) (p : ℝ × ℝ) : ℝ :=
  decay θ a (p.1-p.2) * halfExp θ p.2

private theorem decay_int (θ a : ℝ) (hθ : 0 < θ) (ha : -1 < a) :
    Integrable (decay θ a) := by
  have hp : IntegrableOn (fun x : ℝ => x^a * exp (-(θ/2)*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (b := θ/2) ha zero_lt_one (by positivity)
  have hpos : IntegrableOn (decay θ a) (Ioi 0) := by
    apply hp.congr_fun _ measurableSet_Ioi
    intro x hx
    simp [decay, abs_of_nonneg (mem_Ioi.mp hx).le]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  change IntegrableOn (fun x : ℝ => decay θ a (-x)) ((fun x : ℝ => -x) ⁻¹' Iio 0)
  have he : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by
    ext x
    simp
  rw [he]
  have hf : (fun x : ℝ => decay θ a (-x)) = decay θ a := by
    funext x
    unfold decay
    rw [abs_neg]
  rwa [hf]

private theorem halfExp_int (θ : ℝ) (hθ : 0 < θ) : Integrable (halfExp θ) := by
  unfold halfExp
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

private theorem major_int (θ a : ℝ) (hθ : 0 < θ) (ha : -1 < a) :
    Integrable (major θ a) Leb2 := by
  have h := (decay_int θ a hθ ha).mul_prod (halfExp_int θ hθ)
  exact (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable h

private theorem major_nonneg (θ a : ℝ) (p : ℝ × ℝ) : 0 ≤ major θ a p := by
  unfold major decay halfExp
  apply mul_nonneg (by positivity)
  exact Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

private theorem le_major (θ a : ℝ) (hθ : 0 < θ) (p : ℝ × ℝ)
    (hu : 0 ≤ p.1) (hv : 0 ≤ p.2) :
    exp (-θ*(p.1+p.2)) * |p.1-p.2|^a ≤ major θ a p := by
  unfold major decay halfExp
  rw [indicator_of_mem (show p.2 ∈ Ici (0 : ℝ) from hv)]
  rw [mul_assoc, ← Real.exp_add, mul_comm (|p.1-p.2|^a)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hab : |p.1-p.2| ≤ p.1+p.2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcomp : |p.1-p.2| + p.2 ≤ 2*(p.1+p.2) := by linarith
  nlinarith only [mul_nonneg hθ.le (sub_nonneg.mpr hcomp)]

private def reflect (T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (T-p.1, T-p.2)

private theorem reflect_pres (T : ℝ) : MeasurePreserving (reflect T) Leb2 Leb2 := by
  have h₁ : MeasurePreserving (fun x : ℝ => T-x) volume volume := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left (volume : Measure ℝ) T).comp
        (Measure.measurePreserving_neg volume)
  exact h₁.prod h₁

private theorem reflect_embedding (T : ℝ) : MeasurableEmbedding (reflect T) := by
  let e := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft T)
  exact (e.prodCongr e).measurableEmbedding

private theorem ae_off_diag : ∀ᵐ p ∂Leb2, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
  exact Eventually.of_forall (fun u => (volume : Measure ℝ).ae_ne u |>.mono (fun _ h => h.symm))

private theorem integral_bound (H K θ T : ℝ) (hH₀ : 0 < H) (hH₁ : H < 1) (hK : K < 1)
    (hHK : 1 < 2*H*K) (hθ : 0 < θ) :
    IntegrableOn (integrand H K θ) (square T ×ˢ square T) (Leb2.prod Leb2) ∧
    0 ≤ (∫ z in square T ×ˢ square T, integrand H K θ z ∂(Leb2.prod Leb2)) ∧
    (∫ z in square T ×ˢ square T, integrand H K θ z ∂(Leb2.prod Leb2)) ≤
      exp (2*θ*T) * ((2*H*K)^2 * (∫ p, major θ (2*H*K-2) p ∂Leb2)^2) := by
  let a := 2*H*K-2
  let c := 2*H*K
  let M := major θ a
  let B (z : (ℝ × ℝ) × (ℝ × ℝ)) := (exp (2*θ*T) * c^2) * (M (reflect T z.1) * M z.2)
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hM : Integrable M Leb2 := major_int θ a hθ (by dsimp [a]; linarith)
  have hB : Integrable B (Leb2.prod Leb2) :=
    (((reflect_pres T).integrable_comp_of_integrable hM).mul_prod hM).const_mul _
  have hB₀ (z : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ B z :=
    mul_nonneg (by positivity) (mul_nonneg (major_nonneg _ _ _) (major_nonneg _ _ _))
  have hi₀ (z : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ integrand H K θ z := by
    unfold integrand
    exact mul_nonneg (mul_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _))
      (kernel_nonneg _ _ _)) (kernel_nonneg _ _ _)
  have hmeas : AEStronglyMeasurable (integrand H K θ)
      ((Leb2.prod Leb2).restrict (square T ×ˢ square T)) := by
    apply Measurable.aestronglyMeasurable
    unfold integrand kernel
    fun_prop
  have hds : ∀ᵐ z ∂Leb2.prod Leb2, z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    exact ae_off_diag.mono (fun p hp => ae_off_diag.mono (fun q hq => ⟨hp, hq⟩))
  have hs : MeasurableSet (square T ×ˢ square T) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
  have hdom : ∀ᵐ z ∂(Leb2.prod Leb2).restrict (square T ×ˢ square T),
      integrand H K θ z ≤ B z := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hds] with z hz hdz
    rcases hz with ⟨⟨⟨hu₀, huT⟩, ⟨hv₀, hvT⟩⟩, ⟨⟨hx₀, _⟩, ⟨hy₀, _⟩⟩⟩
    have hp : exp (θ*(z.1.1+z.1.2)) * kernel H K z.1 ≤
        exp (2*θ*T)*c*M (reflect T z.1) := by
      have hb := kernel_bound H K hH₀ hH₁ hK hHK z.1 hu₀ hv₀ hdz.1
      have hm := le_major θ a hθ (reflect T z.1)
        (sub_nonneg.mpr huT) (sub_nonneg.mpr hvT)
      have hd : (reflect T z.1).1 - (reflect T z.1).2 = -(z.1.1-z.1.2) := by
        dsimp [reflect]
        ring
      rw [hd, abs_neg] at hm
      calc
        _ ≤ exp (θ*(z.1.1+z.1.2)) * (c*|z.1.1-z.1.2|^a) :=
          mul_le_mul_of_nonneg_left hb (exp_nonneg _)
        _ = (exp (2*θ*T)*c) *
            (exp (-θ*((reflect T z.1).1 + (reflect T z.1).2)) * |z.1.1-z.1.2|^a) := by
          rw [show exp (θ*(z.1.1+z.1.2)) =
                exp (2*θ*T) * exp (-θ*((reflect T z.1).1 + (reflect T z.1).2)) by
            rw [← exp_add]
            congr 1
            dsimp [reflect]
            ring]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg (exp_nonneg _) hc)
    have hq : exp (-θ*(z.2.1+z.2.2)) * kernel H K z.2 ≤ c*M z.2 := by
      calc
        _ ≤ exp (-θ*(z.2.1+z.2.2)) * (c*|z.2.1-z.2.2|^a) :=
          mul_le_mul_of_nonneg_left (kernel_bound H K hH₀ hH₁ hK hHK z.2 hx₀ hy₀ hdz.2)
            (exp_nonneg _)
        _ = c * (exp (-θ*(z.2.1+z.2.2)) * |z.2.1-z.2.2|^a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_major θ a hθ z.2 hx₀ hy₀) hc
    have hfac : integrand H K θ z =
      (exp (θ*(z.1.1+z.1.2)) * kernel H K z.1) *
        (exp (-θ*(z.2.1+z.2.2)) * kernel H K z.2) := by
      unfold integrand
      have hsum : θ*(z.1.1-z.2.1)+θ*(z.1.2-z.2.2) =
          θ*(z.1.1+z.1.2)+(-θ*(z.2.1+z.2.2)) := by ring
      calc
        _ = exp (θ*(z.1.1-z.2.1)+θ*(z.1.2-z.2.2)) * kernel H K z.1 *
            kernel H K z.2 := by rw [exp_add]
        _ = _ := by rw [hsum, exp_add]; ring
    rw [hfac]
    calc
      _ ≤ (exp (2*θ*T)*c*M (reflect T z.1)) * (c*M z.2) :=
        mul_le_mul hp hq (mul_nonneg (exp_nonneg _) (kernel_nonneg _ _ _))
          (mul_nonneg (mul_nonneg (exp_nonneg _) hc) (major_nonneg _ _ _))
      _ = B z := by dsimp [B]; ring
  have hi : IntegrableOn (integrand H K θ) (square T ×ˢ square T) (Leb2.prod Leb2) := by
    apply hB.integrableOn.mono' hmeas
    exact hdom.mono (fun z hz => by simpa [Real.norm_eq_abs, abs_of_nonneg (hi₀ z)] using hz)
  refine ⟨hi, integral_nonneg hi₀, ?_⟩
  calc
    _ ≤ ∫ z in square T ×ˢ square T, B z ∂(Leb2.prod Leb2) :=
      integral_mono_ae hi hB.integrableOn hdom
    _ ≤ ∫ z, B z ∂(Leb2.prod Leb2) := setIntegral_le_integral hB (Eventually.of_forall hB₀)
    _ = _ := by
      dsimp [B]
      rw [integral_const_mul, integral_prod_mul (fun p => M (reflect T p)) M,
        (reflect_pres T).integral_comp (reflect_embedding T) M]
      dsimp [c, M, a]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_233462.main := by
  intro H K θ σ C hH₀ hH₁ hK₀ hK₁ hHK hθ
  have hb (T : ℝ) := integral_bound H K θ T hH₀ hH₁ hK₁ hHK hθ
  refine ⟨fun T _ => (hb T).1, 0, ?_⟩
  let D := (σ^4*C^2/4) * ((2*H*K)^2*(∫ p, major θ (2*H*K-2) p ∂Leb2)^2)
  have hpow : 0 < 4*H*K := by positivity
  have hlim : Tendsto (fun T : ℝ => D * T^(-(4*H*K))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hpow).const_mul D
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (by positivity) (hb T).2.1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold integralValue
    rw [Real.rpow_neg hT.le]
    calc
      _ ≤ (σ^4*C^2)/(4*T^(4*H*K)*exp (2*θ*T)) *
          (exp (2*θ*T)*((2*H*K)^2*(∫ p, major θ (2*H*K-2) p ∂Leb2)^2)) :=
        mul_le_mul_of_nonneg_left (hb T).2.2 (by positivity)
      _ = _ := by
        dsimp [D]
        have hg : 0 < T^(4*H*K) := Real.rpow_pos_of_pos hT _
        field_simp
