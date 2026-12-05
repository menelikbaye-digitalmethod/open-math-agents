import OMAStatements.S_mo_178848

-- Problem: Regularity of finite variation kernels in the (intersection) of the semimartingale spaces $H^p$
-- Upstream: formal-conjectures statements/mo-178848.lean:0 (declaration OMA.S_mo_178848.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open OMA.S_mo_178848

namespace Mo178848Proof

noncomputable def kernel : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun x => x ^ (-(1 / 2) : ℝ))

theorem measurable_power (r : ℝ) : Measurable (fun x : ℝ => x ^ r) :=
  measurable_of_continuousOn_compl_singleton 0
    (fun x hx => (Real.continuousAt_rpow_const x r (Or.inl hx)).continuousWithinAt)

theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [kernel, indicator_of_mem hx]
    exact Real.rpow_nonneg hx.1.le _
  · simp [kernel, hx]

theorem integrable_kernel : Integrable kernel := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact h.1.integrable_indicator measurableSet_Ioc

theorem square_eq {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖kernel x‖ₑ ^ (2 : ℝ) = ‖x ^ (-1 : ℝ)‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (kernel_nonneg x),
    ENNReal.ofReal_rpow_of_nonneg (kernel_nonneg x) (by norm_num),
    kernel, indicator_of_mem hx,
    ← Real.rpow_mul hx.1.le, show -(1 / 2) * (2 : ℝ) = -1 by norm_num,
    Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]

theorem square_diverges (t : Option NNReal) (ht : ∀ u, t = some u → 0 < u) :
    (∫⁻ x in timeSet t, ‖kernel x‖ₑ ^ (2 : ℝ)) = ∞ := by
  have hInterval : ∃ a : ℝ, 0 < a ∧ Ioo 0 a ⊆ timeSet t ∧ Ioo 0 a ⊆ Ioc 0 1 := by
    cases t with
    | none =>
      exact ⟨1, zero_lt_one, fun _ hx => hx.1, Ioo_subset_Ioc_self⟩
    | some u =>
      have hu : 0 < (u : ℝ) := ht u rfl
      exact ⟨min (u : ℝ) 1, lt_min hu zero_lt_one,
        fun x hx => ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩,
        fun x hx => ⟨hx.1, hx.2.le.trans (min_le_right _ _)⟩⟩
  obtain ⟨a, ha, hAt, hA1⟩ := hInterval
  by_contra! h
  have hInt : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 a) := by
    refine ⟨(measurable_power _).aestronglyMeasurable, ?_⟩
    apply hasFiniteIntegral_iff_enorm.mpr
    have hEq :
        (∫⁻ x in Ioo 0 a, ‖x ^ (-1 : ℝ)‖ₑ) =
          ∫⁻ x in Ioo 0 a, ‖kernel x‖ₑ ^ (2 : ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact (square_eq (hA1 hx)).symm
    rw [hEq]
    exact (lintegral_mono_set hAt).trans_lt (lt_top_iff_ne_top.mpr h)
  have habs := (intervalIntegral.integrableOn_Ioo_rpow_iff ha).1 hInt
  exact (lt_irrefl (-1 : ℝ)) habs

noncomputable def primitive (t : NNReal) : ℝ :=
  ∫ x in Ioc 0 (t : ℝ), kernel x

theorem continuous_primitive : Continuous primitive := by
  have hEq : primitive = fun t : NNReal => ∫ x in (0 : ℝ)..(t : ℝ), kernel x := by
    funext t
    exact (intervalIntegral.integral_of_le t.coe_nonneg).symm
  rw [hEq]
  exact (integrable_kernel.continuous_primitive 0).comp continuous_subtype_val

theorem primitive_boundedVariation : BoundedVariationOn primitive univ := by
  have hm : Monotone primitive := by
    intro u v huv
    apply setIntegral_mono_set integrable_kernel.integrableOn
      (Eventually.of_forall kernel_nonneg)
    exact Eventually.of_forall (Ioc_subset_Ioc_right huv)
  refine (hm.monotoneOn univ).boundedVariationOn (C := ∫ x, kernel x) ?_
  intro u _
  unfold primitive
  rw [abs_of_nonneg (integral_nonneg kernel_nonneg)]
  exact setIntegral_le_integral integrable_kernel (Eventually.of_forall kernel_nonneg)

theorem counterexample (t : Option NNReal) (ht : ∀ u, t = some u → 0 < u) (all : Bool) :
    HasCounterexample t all := by
  let m : MeasurableSpace Unit := ⊤
  let P : Measure Unit := Measure.dirac ()
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  let D : Decomposition Unit P :=
    { filtration := ⊥
      M := 0
      A := fun t _ => primitive t
      b := fun x _ => kernel x
      local_martingale := Locally.of_prop (martingale_zero ℝ ⊥ P)
      continuous_M := Eventually.of_forall fun _ => continuous_const
      adapted_A := stronglyAdapted_const' _ primitive
      continuous_A := Eventually.of_forall fun _ => continuous_primitive
      finite_variation_A := Eventually.of_forall fun _ => primitive_boundedVariation
      measurable_b := ((measurable_power _).indicator measurableSet_Ioc).comp measurable_fst
      integrable_b := Eventually.of_forall fun _ => integrable_kernel.integrableOn
      integral_A := Eventually.of_forall fun _ _ => rfl }
  refine ⟨Unit, m, P, hP, D, 2, by norm_num, ?_, Or.inr ?_⟩
  · intro r hr _
    change (∫⁻ _ : Unit, ‖∫ x in timeSet t, kernel x‖ₑ ^ r ∂P) < ∞
    exact lintegral_const_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hr) (by simp)).ne
  · refine ⟨1, le_rfl, ?_⟩
    change (∫⁻ _ : Unit, (∫⁻ x in timeSet t, ‖kernel x‖ₑ ^ (2 : ℝ)) ^ (1 : ℝ) ∂P) = ∞
    rw [square_diverges t ht]
    simp

end Mo178848Proof

theorem OMA.solution : type_of% @OMA.S_mo_178848.main := by
  intro t ht
  exact ⟨Mo178848Proof.counterexample t ht false, Mo178848Proof.counterexample t ht true⟩
