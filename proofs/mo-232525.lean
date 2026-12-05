import OMAStatements.S_mo_232525

open MeasureTheory ProbabilityTheory

private lemma log_one_add_ge {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2 / 2
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (1 / (1 + x) - 1 + x) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1.ne'
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
      norm_num
    exact (hlog.sub (hasDerivAt_id x)).add hsq
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := fun x hx =>
    (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hf_nonneg : ∀ x ∈ interior (Set.Ici 0), 0 ≤ deriv f x := by
    intro x hx
    have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
    rw [(hf_deriv x (interior_subset hx)).deriv]
    have h1 : 0 < 1 + x := by linarith
    have heq : 1 / (1 + x) - 1 + x = x ^ 2 / (1 + x) := by
      field_simp
      ring
    rw [heq]
    positivity
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont hf_diff hf_nonneg
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  dsimp [f] at h0
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

private lemma gaussian_pdf_mul_quad_exp {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (u * (x + t * (1 - x ^ 2))) =
      ((√(2 * Real.pi * 1))⁻¹ * Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t)))) *
        Real.exp (-((1 + 2 * u * t) / 2) * (x - u / (1 + 2 * u * t)) ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have hden : 1 + 2 * u * t ≠ 0 := by positivity
  have hden2 : 2 + u * t * 4 ≠ 0 := by positivity
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma gaussian_quad_integrable {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (u * (x + t * (1 - x ^ 2)))) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  let g : ℝ → NNReal := fun x => Real.toNNReal (gaussianPDFReal 0 1 x)
  have hg_meas : Measurable g :=
    (measurable_gaussianPDFReal 0 1).real_toNNReal
  have hcoe : (fun x => (g x : ENNReal)) = gaussianPDF 0 1 := by
    ext x
    dsimp [g]
    rw [gaussianPDF_def]
    dsimp only
    rw [ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 x)]
    congr 1
    ext
    exact Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 x)
  rw [← hcoe, integrable_withDensity_iff_integrable_coe_smul hg_meas]
  have hbase : Integrable
      (fun x : ℝ =>
        ((√(2 * Real.pi * 1))⁻¹ * Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t)))) *
          Real.exp (-((1 + 2 * u * t) / 2) * (x - u / (1 + 2 * u * t)) ^ 2)) volume := by
    have hb : 0 < (1 + 2 * u * t) / 2 := by positivity
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_right (u / (1 + 2 * u * t))).const_mul _
  refine hbase.congr (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  change _ = (g x : ℝ) • Real.exp (u * (x + t * (1 - x ^ 2)))
  rw [smul_eq_mul, show (g x : ℝ) = gaussianPDFReal 0 1 x from Real.coe_toNNReal _ hnn,
    gaussian_pdf_mul_quad_exp hu ht x]

private lemma gaussian_quad_integral_le {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    ∫ x : ℝ, Real.exp (u * (x + t * (1 - x ^ 2))) ∂gaussianReal 0 1 ≤
      Real.exp (u ^ 2 * (1 + 2 * t ^ 2) / 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (u * (x + t * (1 - x ^ 2)))) =
      fun x : ℝ =>
        ((√(2 * Real.pi * 1))⁻¹ * Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t)))) *
          Real.exp (-((1 + 2 * u * t) / 2) * (x - u / (1 + 2 * u * t)) ^ 2) := by
    ext x
    rw [smul_eq_mul, gaussian_pdf_mul_quad_exp hu ht x]
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (fun x => Real.exp (-((1 + 2 * u * t) / 2) * x ^ 2))
      (u / (1 + 2 * u * t)),
    integral_gaussian ((1 + 2 * u * t) / 2)]
  have h1ut : 0 < 1 + 2 * u * t := by positivity
  have hsqrt : (√(2 * Real.pi * 1))⁻¹ * √(Real.pi / ((1 + 2 * u * t) / 2)) =
      (1 + 2 * u * t) ^ (-1 / 2 : ℝ) := by
    have hdiv : Real.pi / ((1 + 2 * u * t) / 2) = (2 * Real.pi) / (1 + 2 * u * t) := by
      field_simp
    have h2pi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [mul_one, hdiv, Real.sqrt_div (by positivity), inv_mul_eq_div, div_div,
      mul_comm (√(1 + 2 * u * t)), div_mul_cancel_left₀ h2pi, Real.sqrt_eq_rpow,
      ← Real.rpow_neg h1ut.le]
    norm_num
  have hval :
      ((√(2 * Real.pi * 1))⁻¹ * Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t)))) *
          √(Real.pi / ((1 + 2 * u * t) / 2)) =
        Real.exp (u * t - Real.log (1 + 2 * u * t) / 2 + u ^ 2 / (2 * (1 + 2 * u * t))) := by
    calc ((√(2 * Real.pi * 1))⁻¹ * Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t)))) *
            √(Real.pi / ((1 + 2 * u * t) / 2))
        = ((√(2 * Real.pi * 1))⁻¹ * √(Real.pi / ((1 + 2 * u * t) / 2))) *
            Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t))) := by ring
      _ = (1 + 2 * u * t) ^ (-1 / 2 : ℝ) * Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t))) := by
            rw [hsqrt]
      _ = Real.exp (Real.log (1 + 2 * u * t) * (-1 / 2)) *
            Real.exp (u * t + u ^ 2 / (2 * (1 + 2 * u * t))) := by
            rw [Real.rpow_def_of_pos h1ut]
      _ = Real.exp (u * t - Real.log (1 + 2 * u * t) / 2 + u ^ 2 / (2 * (1 + 2 * u * t))) := by
            rw [← Real.exp_add]
            congr 1
            ring
  rw [hval, Real.exp_le_exp]
  have hlog : 2 * u * t - (2 * u * t) ^ 2 / 2 ≤ Real.log (1 + 2 * u * t) :=
    log_one_add_ge (by positivity)
  have hle1 : 1 ≤ 1 + 2 * u * t := by nlinarith
  have hfrac : u ^ 2 / (2 * (1 + 2 * u * t)) ≤ u ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  linarith

private lemma gaussian_singleton_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    P {ω | Z ω = 0} = 0 := by
  rw [show {ω | Z ω = 0} = Z ⁻¹' {(0 : ℝ)} from rfl,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton (0 : ℝ)),
    hZ.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
  exact setLIntegral_measure_zero {0} _ Real.volume_singleton

private lemma one_sided_quotient_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Ω → ℝ)
    (hIndep : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    {t : ℝ} (ht : 0 < t) :
    (P {ω | t ≤ (∑ i, α i * X i ω) / (∑ i, α i * (X i ω) ^ 2)}).toReal ≤
      Real.exp (-(t ^ 2 / (2 * (1 + 2 * t ^ 2))) *
        (∑ i, α i) ^ 2 / (∑ i, α i ^ 2)) := by
  let S1 : ℝ := ∑ i, α i
  let S2 : ℝ := ∑ i, α i ^ 2
  have hS1 : 0 < S1 := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS2 : 0 < S2 := Finset.sum_pos (fun i _ => sq_pos_of_pos (hα i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let θ : ℝ := t * S1 / ((1 + 2 * t ^ 2) * S2)
  have hθ : 0 ≤ θ := by positivity
  let f : Fin n → ℝ → ℝ := fun i x => Real.exp (θ * α i * (x + t * (1 - x ^ 2)))
  have hf_meas : ∀ i, Measurable (f i) := fun i => by fun_prop
  have hf_int_law : ∀ i, Integrable (f i) (gaussianReal 0 1) := fun i =>
    gaussian_quad_integrable (mul_nonneg hθ (hα i).le) ht
  have hf_int_P : ∀ i, Integrable (fun ω => f i (X i ω)) P := fun i =>
    (integrable_map_measure (hf_meas i).aestronglyMeasurable (hLaw i).aemeasurable).mp
      ((hLaw i).map_eq.symm ▸ hf_int_law i)
  have hprod_int : Integrable (fun ω => ∏ i, f i (X i ω)) P := by
    have hpi_eq : (fun i => P.map (X i)) = fun _ => gaussianReal 0 1 :=
      funext fun i => (hLaw i).map_eq
    have hpi : Integrable (fun x : Fin n → ℝ => ∏ i, f i (x i))
        (Measure.pi fun i => P.map (X i)) := by
      rw [hpi_eq]
      exact Integrable.fintype_prod hf_int_law
    rw [← hIndep.map_fun_eq_pi_map (fun i => (hLaw i).aemeasurable)] at hpi
    have hm_pi : Measurable (fun x : Fin n → ℝ => ∏ i, f i (x i)) :=
      Finset.measurable_fun_prod Finset.univ fun i _ =>
        (hf_meas i).comp (measurable_pi_apply i)
    have hm_X : AEMeasurable (fun ω => fun i => X i ω) P :=
      aemeasurable_pi_iff.mpr fun i => (hLaw i).aemeasurable
    exact (integrable_map_measure hm_pi.aestronglyMeasurable hm_X).mp hpi
  have hprod_eq : ∫ ω, ∏ i, f i (X i ω) ∂P = ∏ i, ∫ ω, f i (X i ω) ∂P :=
    hIndep.integral_fun_prod_comp (fun i => (hLaw i).aemeasurable)
      (fun i => (hf_meas i).aestronglyMeasurable)
  have hprod_le : ∫ ω, ∏ i, f i (X i ω) ∂P ≤
      Real.exp (θ ^ 2 * (1 + 2 * t ^ 2) / 2 * S2) := by
    rw [hprod_eq]
    have hterm : ∀ i, ∫ ω, f i (X i ω) ∂P ≤
        Real.exp ((θ * α i) ^ 2 * (1 + 2 * t ^ 2) / 2) := fun i => by
      have hid : (fun ω => f i (X i ω)) = f i ∘ X i := rfl
      rw [hid, (hLaw i).integral_comp (hf_meas i).aestronglyMeasurable]
      exact gaussian_quad_integral_le (mul_nonneg hθ (hα i).le) ht
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ ∫ ω, f i (X i ω) ∂P := fun i _ =>
      integral_nonneg fun ω => (Real.exp_pos _).le
    have hprod_bound := Finset.prod_le_prod hnonneg (fun i _ => hterm i)
    refine hprod_bound.trans_eq ?_
    rw [← Real.exp_sum]
    congr 1
    have hsum_eq : ∑ i, (θ * α i) ^ 2 * (1 + 2 * t ^ 2) / 2 =
        θ ^ 2 * (1 + 2 * t ^ 2) / 2 * S2 := by
      dsimp [S2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    exact hsum_eq
  let A : Set Ω := {ω | t ≤ (∑ i, α i * X i ω) / (∑ i, α i * (X i ω) ^ 2)}
  let B : Set Ω := {ω | Real.exp (θ * t * S1) ≤ ∏ i, f i (X i ω)}
  let N : Set Ω := {ω | X ⟨0, hn⟩ ω = 0}
  have hN : P N = 0 := gaussian_singleton_zero (hLaw ⟨0, hn⟩)
  have hAB : A ⊆ B ∪ N := by
    intro ω hω
    by_cases h0 : X ⟨0, hn⟩ ω = 0
    · exact Or.inr h0
    · left
      have hden : 0 < ∑ i, α i * (X i ω) ^ 2 := by
        refine Finset.sum_pos' (fun i _ => mul_nonneg (hα i).le (sq_nonneg _)) ?_
        exact ⟨⟨0, hn⟩, Finset.mem_univ _, mul_pos (hα _) (sq_pos_of_ne_zero h0)⟩
      have hnum : t * ∑ i, α i * (X i ω) ^ 2 ≤ ∑ i, α i * X i ω := (le_div_iff₀ hden).mp hω
      have hlin : t * S1 ≤ ∑ i, α i * (X i ω + t * (1 - (X i ω) ^ 2)) := by
        have hexp : ∑ i, α i * (X i ω + t * (1 - (X i ω) ^ 2)) =
            (∑ i, α i * X i ω) + t * S1 - t * ∑ i, α i * (X i ω) ^ 2 := by
          dsimp [S1]
          simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : ∑ x, α x * t = t * ∑ x, α x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          have h2 : ∑ x, α x * (t * (X x ω) ^ 2) = t * ∑ x, α x * (X x ω) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        linarith
      dsimp [B]
      have hprod_exp : ∏ i, f i (X i ω) =
          Real.exp (θ * ∑ i, α i * (X i ω + t * (1 - (X i ω) ^ 2))) := by
        dsimp [f]
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hprod_exp, Real.exp_le_exp]
      calc θ * t * S1 = θ * (t * S1) := by ring
        _ ≤ θ * ∑ i, α i * (X i ω + t * (1 - (X i ω) ^ 2)) := mul_le_mul_of_nonneg_left hlin hθ
  have hmeas_le : P A ≤ P B := by
    calc P A ≤ P (B ∪ N) := measure_mono hAB
      _ ≤ P B + P N := measure_union_le B N
      _ = P B := by rw [hN, add_zero]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
    hprod_int (Real.exp (θ * t * S1))
  have hP_B_le : (P B).toReal ≤
      Real.exp (-(θ * t * S1) + θ ^ 2 * (1 + 2 * t ^ 2) / 2 * S2) := by
    have hε : 0 < Real.exp (θ * t * S1) := Real.exp_pos _
    have h1 : P.real B ≤ (∫ ω, ∏ i, f i (X i ω) ∂P) / Real.exp (θ * t * S1) :=
      (le_div_iff₀' hε).mpr hmarkov
    rw [Measure.real_def] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ hε]
    calc ∫ ω, ∏ i, f i (X i ω) ∂P
        ≤ Real.exp (θ ^ 2 * (1 + 2 * t ^ 2) / 2 * S2) := hprod_le
      _ = Real.exp (-(θ * t * S1) + θ ^ 2 * (1 + 2 * t ^ 2) / 2 * S2) *
            Real.exp (θ * t * S1) := by rw [← Real.exp_add]; congr 1; ring
  have htoReal : (P A).toReal ≤ (P B).toReal :=
    ENNReal.toReal_mono (measure_ne_top P B) hmeas_le
  refine htoReal.trans (hP_B_le.trans_eq ?_)
  congr 1
  dsimp [θ, S1, S2]
  have h1t : 1 + 2 * t ^ 2 ≠ 0 := by positivity
  have hS2ne : ∑ i, α i ^ 2 ≠ 0 := hS2.ne'
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_232525.main := by
  intro Ω _ P _ n hn X hIndep hLaw α hα t ht
  let R : Ω → ℝ := fun ω => (∑ i, α i * X i ω) / (∑ i, α i * (X i ω) ^ 2)
  let A1 : Set Ω := {ω | t ≤ R ω}
  let A2 : Set Ω := {ω | t ≤ -R ω}
  have hsub : {ω | t ≤ |R ω|} ⊆ A1 ∪ A2 := by
    intro ω hω
    change t ≤ |R ω| at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hneg_indep : iIndepFun (fun i ω => -X i ω) P :=
    hIndep.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hneg_law : ∀ i, HasLaw (fun ω => -X i ω) (gaussianReal 0 1) P := fun i => by
    have h := gaussianReal_neg (hLaw i)
    simp only [neg_zero] at h
    exact h
  have hb1 := one_sided_quotient_bound hn X hIndep hLaw α hα ht
  have hb2 := one_sided_quotient_bound hn (fun i ω => -X i ω) hneg_indep hneg_law α hα ht
  have hA2_eq : A2 = {ω | t ≤ (∑ i, α i * (-X i ω)) / (∑ i, α i * (-X i ω) ^ 2)} := by
    ext ω
    simp only [A2, R, mul_neg, Finset.sum_neg_distrib, neg_sq, neg_div]
  have hb2' : (P A2).toReal ≤
      Real.exp (-(t ^ 2 / (2 * (1 + 2 * t ^ 2))) * (∑ i, α i) ^ 2 / (∑ i, α i ^ 2)) := by
    rw [hA2_eq]
    exact hb2
  have hmeas : P {ω | t ≤ |R ω|} ≤ P A1 + P A2 :=
    (measure_mono hsub).trans (measure_union_le A1 A2)
  have hreal : (P {ω | t ≤ |R ω|}).toReal ≤ (P A1).toReal + (P A2).toReal := by
    calc (P {ω | t ≤ |R ω|}).toReal
        ≤ (P A1 + P A2).toReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A1, measure_ne_top P A2⟩) hmeas
      _ = (P A1).toReal + (P A2).toReal := ENNReal.toReal_add (measure_ne_top P A1) (measure_ne_top P A2)
  linarith
