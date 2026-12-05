import OMAStatements.S_mo_296946
import Mathlib

noncomputable section

open scoped unitInterval InnerProductSpace ComplexConjugate Polynomial
open scoped BoundedContinuousFunction ENNReal
open MeasureTheory Set Filter Topology

namespace MO296946

abbrev H := MeasureTheory.Lp ℂ 2 (volume : Measure I)

private def seg (k : ℕ) : Set I :=
  Subtype.val ⁻¹' Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1))

private lemma measurableSet_seg (k : ℕ) : MeasurableSet (seg k) :=
  measurableSet_Ioo.preimage measurable_subtype_coe

private def orthoVec (k : ℕ) : H :=
  indicatorConstLp 2 (measurableSet_seg k) (measure_ne_top volume _) (1 : ℂ)

private lemma orthoVec_ne_zero (k : ℕ) : orthoVec k ≠ 0 := by
  have hk1 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
  have hk2 : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt <;> linarith
  have hk3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hsub : Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)) ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx => ⟨hk1.trans hx.1.le, hx.2.le.trans hk3⟩
  have him : Subtype.val '' seg k = Ioo (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 1)) := by
    rw [seg, Subtype.image_preimage_coe]
    exact inter_eq_right.mpr hsub
  have hvol : 0 < volume (seg k) := by
    rw [unitInterval.volume_apply, him, Real.volume_Ioo]
    simpa [ENNReal.ofReal_pos] using sub_pos.mpr hk2
  have hreal : 0 < volume.real (seg k) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hvol.ne' (measure_ne_top volume _)
  have hinner : ⟪orthoVec k, orthoVec k⟫_ℂ ≠ 0 := by
    rw [orthoVec, L2.inner_indicatorConstLp_one_indicatorConstLp_one, inter_self]
    exact Complex.ofReal_ne_zero.mpr hreal.ne'
  intro h0
  rw [h0, inner_zero_left] at hinner
  exact hinner rfl

private lemma orthoVec_pairwise : Pairwise fun i j : ℕ => ⟪orthoVec i, orthoVec j⟫_ℂ = 0 := by
  intro i j hij
  have hdisj : seg i ∩ seg j = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hlt 1
      have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hle
      exact (hi.1.trans_le (hj.2.le.trans hdiv)).false
    · have hle : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hlt 1
      have hdiv : 1 / ((i : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) hle
      exact (hj.1.trans_le (hi.2.le.trans hdiv)).false
  rw [orthoVec, orthoVec, L2.inner_indicatorConstLp_one_indicatorConstLp_one, hdisj]
  simp

private lemma not_finiteDimensional_H : ¬ FiniteDimensional ℂ H := by
  intro hfin
  set n := Module.finrank ℂ H + 1
  have hli : LinearIndependent ℂ (fun k : Fin n => orthoVec k) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun k => orthoVec_ne_zero k)
      (fun i j hij => orthoVec_pairwise (Fin.val_ne_of_ne hij))
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private def ker (x : I) : H :=
  indicatorConstLp 2 (measurableSet_Iic (a := x)) (measure_ne_top volume _) (1 : ℂ)

private lemma inner_ker_ker (x y : I) : ⟪ker x, ker y⟫_ℂ = min (x : ℝ) (y : ℝ) := by
  rw [ker, ker, L2.inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic,
    Measure.real_def, unitInterval.volume_Iic]
  have hnonneg : (0 : ℝ) ≤ ((min x y : I) : ℝ) := (min x y).2.1
  rw [ENNReal.toReal_ofReal hnonneg]
  rcases le_total x y with hxy | hxy
  · have hcoe : (x : ℝ) ≤ (y : ℝ) := hxy
    simp [min_eq_left hxy, min_eq_left hcoe]
  · have hcoe : (y : ℝ) ≤ (x : ℝ) := hxy
    simp [min_eq_right hxy, min_eq_right hcoe]

private lemma norm_ker_sq (x : I) : ‖ker x‖ ^ 2 = (x : ℝ) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_ker_ker]
  simp

private lemma norm_ker_le_one (x : I) : ‖ker x‖ ≤ 1 := by
  have hsq : ‖ker x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [norm_ker_sq]
    simpa using x.2.2
  nlinarith [norm_nonneg (ker x)]

private lemma norm_ker_sub_ker_sq (x y : I) : ‖ker x - ker y‖ ^ 2 = dist x y := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
    inner_ker_ker, inner_ker_ker, inner_ker_ker, inner_ker_ker, RCLike.re_to_complex]
  simp only [Subtype.dist_eq, Real.dist_eq, Complex.sub_re, Complex.ofReal_re]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hxy
  · rw [min_eq_left hxy, min_eq_right hxy, min_self, min_self, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · rw [min_eq_right hxy, min_eq_left hxy, min_self, min_self, abs_of_nonneg (sub_nonneg.mpr hxy)]
    ring

private lemma norm_ker_sub_ker (x y : I) : ‖ker x - ker y‖ = √(dist x y) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq dist_nonneg (norm_nonneg _), norm_ker_sub_ker_sq]

private lemma continuous_ker : Continuous ker := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy => ?_⟩
  rw [dist_eq_norm, norm_ker_sub_ker]
  exact (Real.sqrt_lt' hε).mpr hy

private def V_cont_apply (f : H) : C(I, ℂ) where
  toFun x := ⟪ker x, f⟫_ℂ
  continuous_toFun := continuous_ker.inner continuous_const

private def V_cont : H →L[ℂ] C(I, ℂ) :=
  LinearMap.mkContinuous
    { toFun := V_cont_apply
      map_add' := fun f g => by
        ext x
        exact inner_add_right (ker x) f g
      map_smul' := fun c f => by
        ext x
        exact inner_smul_right (ker x) f c }
    1
    (fun f => by
      rw [one_mul]
      refine ContinuousMap.norm_le _ (norm_nonneg f) |>.mpr fun x => ?_
      change ‖⟪ker x, f⟫_ℂ‖ ≤ ‖f‖
      calc
        ‖⟪ker x, f⟫_ℂ‖ ≤ ‖ker x‖ * ‖f‖ := norm_inner_le_norm (ker x) f
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_ker_le_one x) (norm_nonneg f)
        _ = ‖f‖ := one_mul _)

private def V : H →L[ℂ] H :=
  (ContinuousMap.toLp 2 (volume : Measure I) ℂ).comp V_cont

private lemma isCompactOperator_V : IsCompactOperator V := by
  let L : C(I, ℂ) →L[ℂ] (I →ᵇ ℂ) :=
    (ContinuousMap.linearIsometryBoundedOfCompact I ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let V_bcf : H →L[ℂ] (I →ᵇ ℂ) := L.comp V_cont
  have hV_eq : (V : H → H) = (BoundedContinuousFunction.toLp 2 (volume : Measure I) ℂ) ∘ V_bcf := by
    ext f
    rfl
  have hV_bcf : IsCompactOperator V_bcf := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall V_bcf.toLinearMap zero_lt_one).mpr ?_
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall 0 1) _ ?_ ?_
    · rintro g x ⟨f, hf, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
      change ‖⟪ker x, f⟫_ℂ‖ ≤ 1
      calc
        ‖⟪ker x, f⟫_ℂ‖ ≤ ‖ker x‖ * ‖f‖ := norm_inner_le_norm (ker x) f
        _ ≤ 1 * 1 := mul_le_mul (norm_ker_le_one x) hf (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · refine Metric.equicontinuous_of_continuity_modulus Real.sqrt
        (by simpa using Real.continuous_sqrt.tendsto 0) _ fun x y g => ?_
      rcases g with ⟨g, ⟨f, hf, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hf
      change dist ⟪ker x, f⟫_ℂ ⟪ker y, f⟫_ℂ ≤ √(dist x y)
      calc
        dist ⟪ker x, f⟫_ℂ ⟪ker y, f⟫_ℂ = ‖⟪ker x - ker y, f⟫_ℂ‖ := by
          rw [dist_eq_norm, ← inner_sub_left]
        _ ≤ ‖ker x - ker y‖ * ‖f‖ := norm_inner_le_norm _ f
        _ ≤ √(dist x y) * 1 := by
          rw [norm_ker_sub_ker]
          exact mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)
        _ = √(dist x y) := mul_one _
  convert hV_bcf.clm_comp (BoundedContinuousFunction.toLp 2 (volume : Measure I) ℂ)
  · rfl

private def extI (g : C(I, ℂ)) (t : ℝ) : ℂ :=
  g (Set.projIcc 0 1 zero_le_one t)

private lemma continuous_extI (g : C(I, ℂ)) : Continuous (extI g) :=
  g.continuous.comp continuous_projIcc

private lemma extI_coe (g : C(I, ℂ)) (x : I) : extI g (x : ℝ) = g x := by
  simp [extI, Set.projIcc_val]

private lemma setIntegral_Iic_unitInterval (h : ℝ → ℂ) (x : I) :
    ∫ u in Set.Iic x, h (u : ℝ) ∂(volume : Measure I) = ∫ t in (0 : ℝ)..(x : ℝ), h t := by
  rw [← integral_indicator measurableSet_Iic]
  have hind : (fun u : I => (Set.Iic x).indicator (fun v : I => h (v : ℝ)) u) =
      fun u : I => (Set.Iic (x : ℝ)).indicator h (u : ℝ) := by
    ext u
    by_cases hu : u ≤ x <;> simp [hu, Subtype.coe_le_coe]
  have hinter : Icc (0 : ℝ) 1 ∩ Iic (x : ℝ) = Icc 0 (x : ℝ) := by
    ext t
    exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, ht.2.trans x.2.2⟩, ht.2⟩⟩
  have hsub : ∫ u : I, (Set.Iic (x : ℝ)).indicator h (u : ℝ) ∂(Measure.comap Subtype.val volume) =
      ∫ t in Icc (0 : ℝ) 1, (Set.Iic (x : ℝ)).indicator h t ∂volume :=
    integral_subtype_comap measurableSet_Icc _
  rw [hind]
  change ∫ u : I, (Set.Iic (x : ℝ)).indicator h (u : ℝ) ∂(Measure.comap Subtype.val volume) = _
  rw [hsub, setIntegral_indicator measurableSet_Iic, hinter,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le x.2.1]

private lemma V_cont_toLp_apply (g : C(I, ℂ)) (x : I) :
    V_cont (ContinuousMap.toLp 2 (volume : Measure I) ℂ g) x =
      ∫ t in (0 : ℝ)..(x : ℝ), extI g t := by
  change ⟪ker x, ContinuousMap.toLp 2 (volume : Measure I) ℂ g⟫_ℂ = _
  rw [ker, L2.inner_indicatorConstLp_one]
  have hcongr : ∫ u in Set.Iic x, (ContinuousMap.toLp 2 (volume : Measure I) ℂ g) u ∂volume =
      ∫ u in Set.Iic x, extI g (u : ℝ) ∂volume := by
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := (volume : Measure I))
      (𝕜 := ℂ) g] with u hu _
    rw [hu, extI_coe]
  rw [hcongr, setIntegral_Iic_unitInterval]

private lemma norm_V_cont_pow_le :
    ∀ (m : ℕ) (f : H) (x : I), ‖V_cont ((V ^ m) f) x‖ ≤ (x : ℝ) ^ m / (m.factorial : ℝ) * ‖f‖
  | 0, f, x => by
    simp only [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul]
    change ‖⟪ker x, f⟫_ℂ‖ ≤ ‖f‖
    calc
      ‖⟪ker x, f⟫_ℂ‖ ≤ ‖ker x‖ * ‖f‖ := norm_inner_le_norm (ker x) f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_ker_le_one x) (norm_nonneg f)
      _ = ‖f‖ := one_mul _
  | m + 1, f, x => by
    have ih := norm_V_cont_pow_le m f
    have hpow : (V ^ (m + 1)) f =
        ContinuousMap.toLp 2 (volume : Measure I) ℂ (V_cont ((V ^ m) f)) := by
      rw [pow_succ']
      rfl
    rw [hpow, V_cont_toLp_apply]
    have hcont1 : Continuous (fun t : ℝ => ‖extI (V_cont ((V ^ m) f)) t‖) :=
      (continuous_extI _).norm
    have hcont2 : Continuous (fun t : ℝ => t ^ m / (m.factorial : ℝ) * ‖f‖) := by fun_prop
    have hmono : ∫ t in (0 : ℝ)..(x : ℝ), ‖extI (V_cont ((V ^ m) f)) t‖ ≤
        ∫ t in (0 : ℝ)..(x : ℝ), (t ^ m / (m.factorial : ℝ) * ‖f‖) := by
      refine intervalIntegral.integral_mono_on x.2.1 (hcont1.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _) ?_
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.2.2⟩
      have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, htI⟩ := Set.projIcc_of_mem zero_le_one htI
      change ‖V_cont ((V ^ m) f) (Set.projIcc 0 1 zero_le_one t)‖ ≤ _
      rw [hproj]
      exact ih ⟨t, htI⟩
    have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc
      ‖∫ t in (0 : ℝ)..(x : ℝ), extI (V_cont ((V ^ m) f)) t‖
          ≤ ∫ t in (0 : ℝ)..(x : ℝ), ‖extI (V_cont ((V ^ m) f)) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm x.2.1
      _ ≤ ∫ t in (0 : ℝ)..(x : ℝ), (t ^ m / (m.factorial : ℝ) * ‖f‖) := hmono
      _ = (∫ t in (0 : ℝ)..(x : ℝ), t ^ m) / (m.factorial : ℝ) * ‖f‖ := by
        simp_rw [div_eq_mul_inv, mul_assoc]
        rw [intervalIntegral.integral_mul_const]
      _ = ((x : ℝ) ^ (m + 1) / (m + 1 : ℝ)) / (m.factorial : ℝ) * ‖f‖ := by
        rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      _ = (x : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) * ‖f‖ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp

private lemma norm_V_pow_succ_le (m : ℕ) : ‖V ^ (m + 1)‖ ≤ 1 / (m.factorial : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have hpow : (V ^ (m + 1)) f =
      ContinuousMap.toLp 2 (volume : Measure I) ℂ (V_cont ((V ^ m) f)) := by
    rw [pow_succ']
    rfl
  have hcont_norm : ‖V_cont ((V ^ m) f)‖ ≤ 1 / (m.factorial : ℝ) * ‖f‖ := by
    refine ContinuousMap.norm_le _ (by positivity) |>.mpr fun x => ?_
    calc
      ‖V_cont ((V ^ m) f) x‖ ≤ (x : ℝ) ^ m / (m.factorial : ℝ) * ‖f‖ := norm_V_cont_pow_le m f x
      _ ≤ 1 ^ m / (m.factorial : ℝ) * ‖f‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ x.2.1 x.2.2 m) (by positivity)
      _ = 1 / (m.factorial : ℝ) * ‖f‖ := by rw [one_pow]
  have htoLp : ‖(ContinuousMap.toLp 2 (volume : Measure I) ℂ : C(I, ℂ) →L[ℂ] H)‖ ≤ 1 := by
    have h := ContinuousMap.toLp_norm_le (E := ℂ) (volume : Measure I) (p := (2 : ℝ≥0∞)) (𝕜 := ℂ)
    simpa [measureUnivNNReal] using h
  rw [hpow]
  calc
    ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ (V_cont ((V ^ m) f))‖
        ≤ ‖(ContinuousMap.toLp 2 (volume : Measure I) ℂ : C(I, ℂ) →L[ℂ] H)‖ *
          ‖V_cont ((V ^ m) f)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (1 / (m.factorial : ℝ) * ‖f‖) :=
      mul_le_mul htoLp hcont_norm (norm_nonneg (V_cont ((V ^ m) f))) zero_le_one
    _ = 1 / (m.factorial : ℝ) * ‖f‖ := one_mul _

private lemma re_inner_V_toLp_nonneg (g : C(I, ℂ)) :
    0 ≤ Complex.re ⟪V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g),
      ContinuousMap.toLp 2 (volume : Measure I) ℂ g⟫_ℂ := by
  let F : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, extI g t
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (extI g u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right ((continuous_extI g).intervalIntegrable _ _)
      ((continuous_extI g).stronglyMeasurableAtFilter _ _) ((continuous_extI g).continuousAt)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF_deriv u).continuousAt
  have hnorm_deriv : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ => ⟪F t, F t⟫_ℂ) (⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ) u :=
    fun u => (hF_deriv u).inner ℂ (hF_deriv u)
  have hcont_int : Continuous (fun u : ℝ => ⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ) :=
    (hF_cont.inner (continuous_extI g)).add ((continuous_extI g).inner hF_cont)
  have hFTC : ∫ u in (0 : ℝ)..1, (⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ) =
      ((‖F 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hnorm_deriv u)
      (hcont_int.intervalIntegrable 0 1)]
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    rw [hF0, inner_zero_left, sub_zero, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hV_eq : V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g) =
      ContinuousMap.toLp 2 (volume : Measure I) ℂ (V_cont (ContinuousMap.toLp 2 volume ℂ g)) :=
    rfl
  have hVg_apply : ∀ u : I, V_cont (ContinuousMap.toLp 2 (volume : Measure I) ℂ g) u = F u :=
    fun u => V_cont_toLp_apply g u
  have h1 : ⟪V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g),
      ContinuousMap.toLp 2 (volume : Measure I) ℂ g⟫_ℂ =
      ∫ u : I, ⟪F (u : ℝ), extI g (u : ℝ)⟫_ℂ ∂volume := by
    rw [hV_eq, ContinuousMap.inner_toLp]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [hVg_apply u, extI_coe, RCLike.inner_apply, mul_comm]
  have h2 : ⟪ContinuousMap.toLp 2 (volume : Measure I) ℂ g,
      V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g)⟫_ℂ =
      ∫ u : I, ⟪extI g (u : ℝ), F (u : ℝ)⟫_ℂ ∂volume := by
    rw [hV_eq, ContinuousMap.inner_toLp]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [hVg_apply u, extI_coe, RCLike.inner_apply, mul_comm]
  have hsum_int :
      ⟪V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g),
        ContinuousMap.toLp 2 (volume : Measure I) ℂ g⟫_ℂ +
      ⟪ContinuousMap.toLp 2 (volume : Measure I) ℂ g,
        V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g)⟫_ℂ =
      ((‖F 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, h2, ← integral_add]
    · have hsub : ∫ u : I, (⟪F (u : ℝ), extI g (u : ℝ)⟫_ℂ + ⟪extI g (u : ℝ), F (u : ℝ)⟫_ℂ)
          ∂(Measure.comap Subtype.val volume) =
          ∫ u in Icc (0 : ℝ) 1, (⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ) ∂volume :=
        integral_subtype_comap (s := Icc (0 : ℝ) 1) measurableSet_Icc
          (fun u : ℝ => ⟪F u, extI g u⟫_ℂ + ⟪extI g u, F u⟫_ℂ)
      change ∫ u : I, (⟪F (u : ℝ), extI g (u : ℝ)⟫_ℂ + ⟪extI g (u : ℝ), F (u : ℝ)⟫_ℂ)
          ∂(Measure.comap Subtype.val volume) = _
      rw [hsub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hFTC]
    · exact ((hF_cont.inner (continuous_extI g)).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (((continuous_extI g).inner hF_cont).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hre : 2 * Complex.re ⟪V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g),
      ContinuousMap.toLp 2 (volume : Measure I) ℂ g⟫_ℂ = ‖F 1‖ ^ 2 := by
    have hsymm : ⟪ContinuousMap.toLp 2 (volume : Measure I) ℂ g,
        V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g)⟫_ℂ =
        starRingEnd ℂ ⟪V (ContinuousMap.toLp 2 (volume : Measure I) ℂ g),
          ContinuousMap.toLp 2 (volume : Measure I) ℂ g⟫_ℂ :=
      (inner_conj_symm _ _).symm
    have hre' := congr_arg Complex.re hsum_int
    rw [hsymm, Complex.add_conj, Complex.ofReal_re, Complex.ofReal_re] at hre'
    simpa [two_mul] using hre'
  linarith [sq_nonneg ‖F 1‖]

private lemma re_inner_V_nonneg (f : H) : 0 ≤ Complex.re ⟪V f, f⟫_ℂ := by
  have hdense : DenseRange (ContinuousMap.toLp 2 (volume : Measure I) ℂ : C(I, ℂ) →L[ℂ] H) :=
    ContinuousMap.toLp_denseRange ℂ (volume : Measure I) ℂ (p := (2 : ℝ≥0∞)) (by simp)
  have hcont : Continuous (fun x : H => Complex.re ⟪V x, x⟫_ℂ) :=
    Complex.continuous_re.comp (V.continuous.inner continuous_id)
  have hclosed : IsClosed { x : H | (0 : ℝ) ≤ Complex.re ⟪V x, x⟫_ℂ } :=
    isClosed_le continuous_const hcont
  have hmem : f ∈ closure (Set.range (ContinuousMap.toLp 2 (volume : Measure I) ℂ :
      C(I, ℂ) → H)) := by
    rw [hdense.closure_range]
    trivial
  refine hclosed.closure_subset_iff.mpr ?_ hmem
  rintro _ ⟨g, rfl⟩
  exact re_inner_V_toLp_nonneg g

private def neumannTerm (j k : ℕ) : H →L[ℂ] H := (-(j : ℂ) • V) ^ k

private lemma summable_neumann (j : ℕ) : Summable (neumannTerm j) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (j : ℝ)).mul_left (j : ℝ)) ?_
  intro m
  rw [neumannTerm, smul_pow, norm_smul, Complex.norm_pow, _root_.norm_neg, Complex.norm_natCast]
  calc
    (j : ℝ) ^ (m + 1) * ‖V ^ (m + 1)‖
        ≤ (j : ℝ) ^ (m + 1) * (1 / (m.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (norm_V_pow_succ_le m) (by positivity)
    _ = (j : ℝ) * ((j : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [pow_succ']
      ring

private def unitOp (j : ℕ) : (H →L[ℂ] H)ˣ :=
  let S : H →L[ℂ] H := ∑' k : ℕ, neumannTerm j k
  have hhs : HasSum (neumannTerm j) S := (summable_neumann j).hasSum
  have hl : (1 + (j : ℂ) • V) * S = 1 := by
    have hmul : HasSum (fun k => (-(j : ℂ) • V) * neumannTerm j k) ((-(j : ℂ) • V) * S) :=
      ContinuousLinearMap.hasSum (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (-(j : ℂ) • V)) hhs
    have hshift : HasSum (fun k => neumannTerm j (k + 1)) (S - 1) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hhs
      simpa [neumannTerm, pow_zero] using h1
    have hsum_eq : (fun k => (-(j : ℂ) • V) * neumannTerm j k) = fun k => neumannTerm j (k + 1) := by
      ext k
      simp [neumannTerm, pow_succ']
    rw [hsum_eq] at hmul
    have heq : (-(j : ℂ) • V) * S = S - 1 := hmul.unique hshift
    calc
      (1 + (j : ℂ) • V) * S = S - (-(j : ℂ) • V) * S := by
        rw [add_mul, one_mul, neg_smul, neg_mul, sub_neg_eq_add]
      _ = S - (S - 1) := by rw [heq]
      _ = 1 := sub_sub_cancel _ _
  have hr : S * (1 + (j : ℂ) • V) = 1 := by
    have hmul : HasSum (fun k => neumannTerm j k * (-(j : ℂ) • V)) (S * (-(j : ℂ) • V)) :=
      ContinuousLinearMap.hasSum ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (-(j : ℂ) • V))
        hhs
    have hshift : HasSum (fun k => neumannTerm j (k + 1)) (S - 1) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hhs
      simpa [neumannTerm, pow_zero] using h1
    have hsum_eq : (fun k => neumannTerm j k * (-(j : ℂ) • V)) = fun k => neumannTerm j (k + 1) := by
      ext k
      simp [neumannTerm, pow_succ]
    rw [hsum_eq] at hmul
    have heq : S * (-(j : ℂ) • V) = S - 1 := hmul.unique hshift
    calc
      S * (1 + (j : ℂ) • V) = S - S * (-(j : ℂ) • V) := by
        rw [mul_add, mul_one, neg_smul, mul_neg, sub_neg_eq_add]
      _ = S - (S - 1) := by rw [heq]
      _ = 1 := sub_sub_cancel _ _
  ⟨1 + (j : ℂ) • V, S, hl, hr⟩

private def invU (j : ℕ) : H →L[ℂ] H := (((unitOp j)⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)

private lemma unitOp_mul_invU (j : ℕ) : (1 + (j : ℂ) • V) * invU j = 1 := by
  change ((unitOp j : H →L[ℂ] H) * ((unitOp j)⁻¹ : (H →L[ℂ] H)ˣ)) = 1
  simp

private lemma norm_invU_le_one (j : ℕ) : ‖invU j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  set v := invU j w
  have hwu : (1 + (j : ℂ) • V) v = w := by
    have hmul := congrArg (fun op : H →L[ℂ] H => op w) (unitOp_mul_invU j)
    simpa [v] using hmul
  have hre : ‖v‖ ^ 2 ≤ Complex.re ⟪w, v⟫_ℂ := by
    calc
      ‖v‖ ^ 2 = Complex.re ⟪v, v⟫_ℂ := by
        rw [← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      _ ≤ Complex.re ⟪v, v⟫_ℂ + (j : ℝ) * Complex.re ⟪V v, v⟫_ℂ :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (re_inner_V_nonneg v))
      _ = Complex.re ⟪(1 + (j : ℂ) • V) v, v⟫_ℂ := by
        simp [inner_add_left, inner_smul_left]
      _ = Complex.re ⟪w, v⟫_ℂ := by rw [hwu]
  have hcs : Complex.re ⟪w, v⟫_ℂ ≤ ‖w‖ * ‖v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm w v)
  have hsq : ‖v‖ ^ 2 ≤ ‖w‖ * ‖v‖ := hre.trans hcs
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    exact norm_nonneg w
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    nlinarith

private def T (j : ℕ) : H →L[ℂ] H := ((j : ℂ) • V) * invU j

private lemma T_isCompact (j : ℕ) : IsCompactOperator (T j) := by
  change IsCompactOperator (⇑((j : ℂ) • V) ∘ ⇑(invU j))
  exact (isCompactOperator_V.smul (j : ℂ)).comp_clm (invU j)

private lemma T_eq_one_sub (j : ℕ) : T j = 1 - invU j := by
  calc
    T j = ((1 + (j : ℂ) • V) - 1) * invU j := by simp [T]
    _ = (1 + (j : ℂ) • V) * invU j - invU j := by rw [sub_mul, one_mul]
    _ = 1 - invU j := by rw [unitOp_mul_invU]

private lemma commute_V_invU (j : ℕ) : Commute V (invU j) := by
  have hcomm : Commute V (unitOp j : H →L[ℂ] H) := by
    change Commute V (1 + (j : ℂ) • V)
    exact (Commute.one_right V).add_right ((Commute.refl V).smul_right (j : ℂ))
  exact hcomm.units_inv_right

private lemma T_comm (i j : ℕ) : T i * T j = T j * T i := by
  have hcomm_u : Commute (unitOp i : H →L[ℂ] H) (unitOp j : H →L[ℂ] H) := by
    change Commute (1 + (i : ℂ) • V) (1 + (j : ℂ) • V)
    exact ((Commute.one_left _).add_left
      (((Commute.one_right V).add_right ((Commute.refl V).smul_right (j : ℂ))).smul_left (i : ℂ)))
  have hu : Commute (unitOp i) (unitOp j) := Units.ext hcomm_u.eq
  have hcomm_inv : invU i * invU j = invU j * invU i :=
    congrArg Units.val hu.inv_inv.eq
  rw [T_eq_one_sub i, T_eq_one_sub j]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hcomm_inv]
  abel

private lemma T_quasinilpotent (j : ℕ) :
    Tendsto (fun n : ℕ => ‖T j ^ n‖ ^ ((n : ℝ)⁻¹)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := max (j : ℝ) 1
  set M : ℝ := (2 * C) / ε
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_nonneg : 0 ≤ M := by positivity
  have hzero : Tendsto (fun m : ℕ => C * (M ^ m / (m.factorial : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (Real.summable_pow_div_factorial M).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) (ε / 2) (half_pos hε)
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hmN : N ≤ m := by omega
  have hNm := hN m hmN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
  have hcomm : Commute ((j : ℂ) • invU j) V := ((commute_V_invU j).symm).smul_left (j : ℂ)
  have hT_eq : T j = ((j : ℂ) • invU j) * V := by
    rw [T, smul_mul_assoc, (commute_V_invU j).eq, ← smul_mul_assoc]
  have hTpow : T j ^ (m + 1) = ((j : ℂ) • invU j) ^ (m + 1) * V ^ (m + 1) := by
    rw [hT_eq, hcomm.mul_pow]
  have hnorm_fac : ‖((j : ℂ) • invU j) ^ (m + 1)‖ ≤ (j : ℝ) ^ (m + 1) := by
    calc
      ‖((j : ℂ) • invU j) ^ (m + 1)‖
          ≤ ‖(j : ℂ) • invU j‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos m)
      _ ≤ (j : ℝ) ^ (m + 1) := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ (m + 1)
        rw [norm_smul, Complex.norm_natCast]
        calc
          (j : ℝ) * ‖invU j‖ ≤ (j : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (norm_invU_le_one j) (Nat.cast_nonneg j)
          _ = (j : ℝ) := mul_one _
  have hTnorm : ‖T j ^ (m + 1)‖ ≤ (ε / 2) ^ (m + 1) := by
    calc
      ‖T j ^ (m + 1)‖ ≤ ‖((j : ℂ) • invU j) ^ (m + 1)‖ * ‖V ^ (m + 1)‖ := by
        rw [hTpow]
        exact norm_mul_le _ _
      _ ≤ (j : ℝ) ^ (m + 1) * (1 / (m.factorial : ℝ)) :=
        mul_le_mul hnorm_fac (norm_V_pow_succ_le m) (norm_nonneg _) (by positivity)
      _ ≤ C ^ (m + 1) * (1 / (m.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (Nat.cast_nonneg j) (le_max_left _ _) (m + 1)
      _ = C * (M ^ m / (m.factorial : ℝ)) * (ε / 2) ^ m := by
        have hM_eq : C = M * (ε / 2) := by
          dsimp [M]
          field_simp
        rw [pow_succ', hM_eq, mul_pow]
        ring
      _ ≤ (ε / 2) * (ε / 2) ^ m :=
        mul_le_mul_of_nonneg_right hNm.le (by positivity)
      _ = (ε / 2) ^ (m + 1) := by rw [pow_succ']
  have hrpow : ‖T j ^ (m + 1)‖ ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤ ε / 2 := by
    calc
      ‖T j ^ (m + 1)‖ ^ (((m + 1 : ℕ) : ℝ)⁻¹)
          ≤ ((ε / 2) ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (norm_nonneg _) hTnorm (by positivity)
      _ = ε / 2 := by
        rw [← Real.rpow_natCast (ε / 2) (m + 1), ← Real.rpow_mul (half_pos hε).le]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [mul_inv_cancel₀ hm1, Real.rpow_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hrpow.trans_lt (half_lt_self hε)

private lemma invU_V_tendsto_zero (g : H) :
    Tendsto (fun j : ℕ => invU j (V g)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖g‖) / ε)
  refine ⟨max N 1, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right N 1) hj
  have hjN : N ≤ j := le_trans (le_max_left N 1) hj
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (j : ℂ) • invU j (V g) = T j g := by
    change (j : ℂ) • ((invU j * V) g) = _
    rw [← (commute_V_invU j).eq]
    rfl
  have hnorm_mul : (j : ℝ) * ‖invU j (V g)‖ ≤ 2 * ‖g‖ := by
    have h1 : (j : ℝ) * ‖invU j (V g)‖ = ‖T j g‖ := by
      rw [← hmul, norm_smul, Complex.norm_natCast]
    rw [h1, T_eq_one_sub j]
    change ‖g - invU j g‖ ≤ 2 * ‖g‖
    calc
      ‖g - invU j g‖ ≤ ‖g‖ + ‖invU j g‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + 1 * ‖g‖ :=
        add_le_add le_rfl ((ContinuousLinearMap.le_opNorm (invU j) g).trans
          (mul_le_mul_of_nonneg_right (norm_invU_le_one j) (norm_nonneg g)))
      _ = 2 * ‖g‖ := by ring
  rw [dist_zero_right]
  have hlt : 2 * ‖g‖ < ε * (j : ℝ) := by
    have h1 : (2 * ‖g‖) / ε < (j : ℝ) := hN.trans_le (Nat.cast_le.mpr hjN)
    exact ((div_lt_iff₀ hε).mp h1).trans_eq (mul_comm _ _)
  nlinarith

private lemma V_toLp_of_hasDerivAt (F F' : ℝ → ℂ) (FC FC' : C(I, ℂ))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t)
    (hF'cont : Continuous F')
    (hF0 : F 0 = 0)
    (hFC : ∀ x : I, FC x = F x)
    (hFC' : ∀ x : I, FC' x = F' x) :
    V (ContinuousMap.toLp 2 (volume : Measure I) ℂ FC') =
      ContinuousMap.toLp 2 (volume : Measure I) ℂ FC := by
  have hcont : V_cont (ContinuousMap.toLp 2 (volume : Measure I) ℂ FC') = FC := by
    ext x
    rw [V_cont_toLp_apply, hFC x]
    have hcongr : ∫ t in (0 : ℝ)..(x : ℝ), extI FC' t = ∫ t in (0 : ℝ)..(x : ℝ), F' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le x.2.1] at ht
        exact ⟨ht.1, ht.2.trans x.2.2⟩
      have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, htI⟩ := Set.projIcc_of_mem zero_le_one htI
      change FC' (Set.projIcc 0 1 zero_le_one t) = F' t
      rw [hproj, hFC' ⟨t, htI⟩]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := F')
      (fun t ht => hderiv t (by rw [Set.uIcc_of_le x.2.1] at ht; exact ⟨ht.1, ht.2.trans x.2.2⟩))
      (hF'cont.intervalIntegrable 0 (x : ℝ)), hF0, sub_zero]
  change ContinuousMap.toLp 2 (volume : Measure I) ℂ
      (V_cont (ContinuousMap.toLp 2 (volume : Measure I) ℂ FC')) = _
  rw [hcont]

private lemma const_approx_range_V (c : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : H, ‖V d - ContinuousMap.toLp 2 (volume : Measure I) ℂ (ContinuousMap.const I c)‖ < ε := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (‖c‖ ^ 2 / ε ^ 2)
  set m : ℕ := m₀ + 1
  have hm_ineq : ‖c‖ ^ 2 / (2 * (m : ℝ) + 1) < ε ^ 2 := by
    have hden : ε ^ 2 > 0 := by positivity
    have h2m : (m₀ : ℝ) < 2 * (m : ℝ) + 1 := by
      have : (m : ℝ) = (m₀ : ℝ) + 1 := Nat.cast_add_one m₀
      linarith
    have hlt : ‖c‖ ^ 2 / ε ^ 2 < 2 * (m : ℝ) + 1 := hm₀.trans h2m
    rw [div_lt_iff₀ (by positivity)] at hlt ⊢
    linarith
  let R : C(I, ℂ) :=
    ⟨fun x => c * (1 - (x : ℂ)) ^ m,
      continuous_const.mul ((continuous_const.sub (Complex.continuous_ofReal.comp
        continuous_subtype_val)).pow m)⟩
  let R' : C(I, ℂ) :=
    ⟨fun x => c * (m : ℂ) * (1 - (x : ℂ)) ^ (m - 1),
      continuous_const.mul ((continuous_const.sub (Complex.continuous_ofReal.comp
        continuous_subtype_val)).pow (m - 1))⟩
  let C_sub_R : C(I, ℂ) := ContinuousMap.const I c - R
  have hR_deriv : V (ContinuousMap.toLp 2 (volume : Measure I) ℂ R') =
      ContinuousMap.toLp 2 (volume : Measure I) ℂ C_sub_R := by
    refine V_toLp_of_hasDerivAt
      (fun t : ℝ => c * (1 - (1 - (t : ℂ)) ^ m))
      (fun t : ℝ => c * (m : ℂ) * (1 - (t : ℂ)) ^ (m - 1))
      C_sub_R R' (fun t _ => ?_) (by fun_prop) (by simp)
      (fun x => by simp [C_sub_R, R, mul_sub]) (fun x => rfl)
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ)) (-1) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) ^ m)
        ((m : ℂ) * (1 - (t : ℂ)) ^ (m - 1) * (-1)) t :=
      h1.pow m
    have h3 : HasDerivAt (fun s : ℝ => c * (1 - (1 - (s : ℂ)) ^ m))
        (c * (-((m : ℂ) * (1 - (t : ℂ)) ^ (m - 1) * (-1)))) t :=
      (h2.const_sub (1 : ℂ)).const_mul c
    convert h3 using 1
    ring
  have hR_norm_sq : ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ R‖ ^ 2 =
      ‖c‖ ^ 2 / (2 * (m : ℝ) + 1) := by
    have hinner : ⟪ContinuousMap.toLp 2 (volume : Measure I) ℂ R,
        ContinuousMap.toLp 2 (volume : Measure I) ℂ R⟫_ℂ =
        ∫ x : I, ((‖c‖ ^ 2 * (1 - (x : ℝ)) ^ (2 * m) : ℝ) : ℂ) ∂volume := by
      rw [ContinuousMap.inner_toLp]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hmul : R x * starRingEnd ℂ (R x) = ((‖R x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj]
        simp [Complex.normSq_eq_norm_sq]
      rw [hmul]
      have hx_norm : ‖R x‖ ^ 2 = ‖c‖ ^ 2 * (1 - (x : ℝ)) ^ (2 * m) := by
        have hx_eq : R x = c * (((1 - (x : ℝ) : ℝ) : ℂ)) ^ m := by
          change c * (1 - (x : ℂ)) ^ m = _
          congr 2
          push_cast
          ring
        rw [hx_eq, norm_mul, norm_pow,
          Complex.norm_real, mul_pow, Real.norm_of_nonneg (sub_nonneg.mpr x.2.2), ← pow_mul,
          mul_comm m 2]
      rw [hx_norm]
    have hre : ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ R‖ ^ 2 =
        Complex.re (∫ x : I, ((‖c‖ ^ 2 * (1 - (x : ℝ)) ^ (2 * m) : ℝ) : ℂ) ∂volume) := by
      rw [← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
    have hsub : ∫ x : I, ((‖c‖ ^ 2 * (1 - (x : ℝ)) ^ (2 * m) : ℝ) : ℂ)
        ∂(Measure.comap Subtype.val volume) =
        ∫ x in Icc (0 : ℝ) 1, ((‖c‖ ^ 2 * (1 - x) ^ (2 * m) : ℝ) : ℂ) ∂volume :=
      integral_subtype_comap (s := Icc (0 : ℝ) 1) measurableSet_Icc
        (fun x : ℝ => ((‖c‖ ^ 2 * (1 - x) ^ (2 * m) : ℝ) : ℂ))
    rw [hre]
    change Complex.re (∫ x : I, ((‖c‖ ^ 2 * (1 - (x : ℝ)) ^ (2 * m) : ℝ) : ℂ)
        ∂(Measure.comap Subtype.val volume)) = _
    rw [hsub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hreal_int : ∫ x in (0 : ℝ)..1, ((‖c‖ ^ 2 * (1 - x) ^ (2 * m) : ℝ) : ℂ) =
        ((∫ x in (0 : ℝ)..1, ‖c‖ ^ 2 * (1 - x) ^ (2 * m) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hreal_int, Complex.ofReal_re, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (2 * m)) 1, sub_zero, sub_self,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hR_norm : ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ R‖ < ε := by
    have hsq : ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ R‖ ^ 2 < ε ^ 2 :=
      hR_norm_sq.symm ▸ hm_ineq
    nlinarith [norm_nonneg (ContinuousMap.toLp 2 (volume : Measure I) ℂ R)]
  refine ⟨ContinuousMap.toLp 2 (volume : Measure I) ℂ R', ?_⟩
  rw [hR_deriv]
  have hsub_eq : ContinuousMap.toLp 2 (volume : Measure I) ℂ C_sub_R -
      ContinuousMap.toLp 2 (volume : Measure I) ℂ (ContinuousMap.const I c) =
      -ContinuousMap.toLp 2 (volume : Measure I) ℂ R := by
    rw [← map_sub, ← map_neg]
    congr 1
    apply ContinuousMap.ext
    intro x
    simp [C_sub_R]
  rw [hsub_eq, norm_neg]
  exact hR_norm

private def polyC (p q : ℝ[X]) : C(I, ℂ) :=
  ⟨fun x => ((p.eval (x : ℝ) : ℝ) : ℂ) + Complex.I * ((q.eval (x : ℝ) : ℝ) : ℂ),
    (Complex.continuous_ofReal.comp (p.continuous.comp continuous_subtype_val)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (q.continuous.comp continuous_subtype_val)))⟩

private lemma polyC_sub_const_mem_range_V (p q : ℝ[X]) :
    V (ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p.derivative q.derivative)) =
      ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
        ContinuousMap.toLp 2 (volume : Measure I) ℂ (ContinuousMap.const I (polyC p q 0)) := by
  let c : ℂ := polyC p q 0
  let P_sub_c : C(I, ℂ) := polyC p q - ContinuousMap.const I c
  have hsub : ContinuousMap.toLp 2 (volume : Measure I) ℂ P_sub_c =
      ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
        ContinuousMap.toLp 2 (volume : Measure I) ℂ (ContinuousMap.const I c) := by
    rw [← map_sub]
  rw [← hsub]
  refine V_toLp_of_hasDerivAt
    (fun t : ℝ => ((p.eval t : ℝ) : ℂ) + Complex.I * ((q.eval t : ℝ) : ℂ) - c)
    (fun t : ℝ => ((p.derivative.eval t : ℝ) : ℂ) +
      Complex.I * ((q.derivative.eval t : ℝ) : ℂ))
    P_sub_c (polyC p.derivative q.derivative) (fun t _ => ?_) (by fun_prop) ?_
    (fun x => rfl) (fun x => rfl)
  · have hp' : HasDerivAt (fun s : ℝ => ((p.eval s : ℝ) : ℂ))
        ((p.derivative.eval t : ℝ) : ℂ) t :=
      (p.hasDerivAt t).ofReal_comp
    have hq' : HasDerivAt (fun s : ℝ => Complex.I * ((q.eval s : ℝ) : ℂ))
        (Complex.I * ((q.derivative.eval t : ℝ) : ℂ)) t :=
      ((q.hasDerivAt t).ofReal_comp).const_mul Complex.I
    exact (hp'.add hq').sub_const c
  · change ((p.eval (0 : ℝ) : ℝ) : ℂ) + Complex.I * ((q.eval (0 : ℝ) : ℝ) : ℂ) - polyC p q 0 = 0
    simp [polyC]

private lemma approx_rearrange (xP xc xf xd xv : H) :
    xP - xc + xd - xv = (xd - xc) + ((xP - xf) + (xf - xv)) := by abel

private lemma dense_range_V (v : H) (δ : ℝ) (hδ : 0 < δ) : ∃ g : H, ‖V g - v‖ < δ := by
  have hdense : DenseRange (ContinuousMap.toLp 2 (volume : Measure I) ℂ : C(I, ℂ) →L[ℂ] H) :=
    ContinuousMap.toLp_denseRange ℂ (volume : Measure I) ℂ (p := (2 : ℝ≥0∞)) (by simp)
  have hv_cl : v ∈ closure (Set.range (ContinuousMap.toLp 2 (volume : Measure I) ℂ :
      C(I, ℂ) → H)) := by
    rw [hdense.closure_range]
    trivial
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp hv_cl (δ / 4) (by linarith)
  rw [dist_comm, dist_eq_norm] at hf
  let fRe : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 fRe (δ / 8) (by linarith)
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 1 fIm (δ / 8) (by linarith)
  have htoLp : ‖(ContinuousMap.toLp 2 (volume : Measure I) ℂ : C(I, ℂ) →L[ℂ] H)‖ ≤ 1 := by
    have h := ContinuousMap.toLp_norm_le (E := ℂ) (volume : Measure I) (p := (2 : ℝ≥0∞)) (𝕜 := ℂ)
    simpa [measureUnivNNReal] using h
  have hP_f : ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
      ContinuousMap.toLp 2 (volume : Measure I) ℂ f‖ < δ / 4 := by
    rw [← map_sub]
    have hPf : ‖polyC p q - f‖ < δ / 4 := by
      have hnorm_Pf : ‖polyC p q - f‖ ≤ ‖p.toContinuousMapOn (Icc (0 : ℝ) 1) - fRe‖ +
          ‖q.toContinuousMapOn (Icc (0 : ℝ) 1) - fIm‖ := by
        refine ContinuousMap.norm_le _ (by positivity) |>.mpr fun x => ?_
        have hre : ‖((p.eval (x : ℝ) - fRe x : ℝ) : ℂ)‖ ≤
            ‖p.toContinuousMapOn (Icc (0 : ℝ) 1) - fRe‖ := by
          rw [Complex.norm_real]
          exact ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc (0 : ℝ) 1) - fRe) x
        have him : ‖Complex.I * ((q.eval (x : ℝ) - fIm x : ℝ) : ℂ)‖ ≤
            ‖q.toContinuousMapOn (Icc (0 : ℝ) 1) - fIm‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          exact ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn (Icc (0 : ℝ) 1) - fIm) x
        have hdecomp : polyC p q x - f x = (((p.eval (x : ℝ) - fRe x : ℝ) : ℂ) +
            Complex.I * ((q.eval (x : ℝ) - fIm x : ℝ) : ℂ)) := by
          apply Complex.ext <;> simp [polyC, fRe, fIm]
        change ‖polyC p q x - f x‖ ≤ _
        rw [hdecomp]
        exact (norm_add_le _ _).trans (add_le_add hre him)
      linarith
    calc
      ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q - f)‖
          ≤ ‖(ContinuousMap.toLp 2 (volume : Measure I) ℂ : C(I, ℂ) →L[ℂ] H)‖ *
            ‖polyC p q - f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖polyC p q - f‖ := mul_le_mul_of_nonneg_right htoLp (norm_nonneg _)
      _ = ‖polyC p q - f‖ := one_mul _
      _ < δ / 4 := hPf
  obtain ⟨d, hd⟩ := const_approx_range_V (polyC p q 0) (δ / 4) (by linarith)
  refine ⟨ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p.derivative q.derivative) + d, ?_⟩
  rw [map_add, polyC_sub_const_mem_range_V, approx_rearrange]
  have htri : ‖(ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
        ContinuousMap.toLp 2 (volume : Measure I) ℂ f) +
        (ContinuousMap.toLp 2 (volume : Measure I) ℂ f - v)‖ ≤
      ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
        ContinuousMap.toLp 2 (volume : Measure I) ℂ f‖ +
      ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ f - v‖ :=
    norm_add_le _ _
  calc
    ‖(V d - ContinuousMap.toLp 2 (volume : Measure I) ℂ (ContinuousMap.const I (polyC p q 0))) +
        ((ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
          ContinuousMap.toLp 2 (volume : Measure I) ℂ f) +
        (ContinuousMap.toLp 2 (volume : Measure I) ℂ f - v))‖
        ≤ ‖V d - ContinuousMap.toLp 2 (volume : Measure I) ℂ (ContinuousMap.const I (polyC p q 0))‖ +
          ‖(ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
            ContinuousMap.toLp 2 (volume : Measure I) ℂ f) +
          (ContinuousMap.toLp 2 (volume : Measure I) ℂ f - v)‖ := norm_add_le _ _
    _ ≤ ‖V d - ContinuousMap.toLp 2 (volume : Measure I) ℂ (ContinuousMap.const I (polyC p q 0))‖ +
        (‖ContinuousMap.toLp 2 (volume : Measure I) ℂ (polyC p q) -
          ContinuousMap.toLp 2 (volume : Measure I) ℂ f‖ +
        ‖ContinuousMap.toLp 2 (volume : Measure I) ℂ f - v‖) := add_le_add le_rfl htri
    _ < δ / 4 + (δ / 4 + δ / 4) := add_lt_add hd (add_lt_add hP_f hf)
    _ < δ := by linarith

private lemma invU_tendsto_zero (v : H) :
    Tendsto (fun j : ℕ => invU j v) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg⟩ := dense_range_V v (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (invU_V_tendsto_zero g)) (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj => ?_⟩
  rw [dist_zero_right]
  have h1 : ‖invU j (v - V g)‖ ≤ ‖v - V g‖ := by
    calc
      ‖invU j (v - V g)‖ ≤ ‖invU j‖ * ‖v - V g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v - V g‖ := mul_le_mul_of_nonneg_right (norm_invU_le_one j) (norm_nonneg _)
      _ = ‖v - V g‖ := one_mul _
  have hvg : ‖v - V g‖ < ε / 2 := by simpa [norm_sub_rev] using hg
  have h2 : ‖invU j (V g)‖ < ε / 2 := by
    simpa [dist_zero_right] using hN j hj
  calc
    ‖invU j v‖ = ‖invU j (v - V g) + invU j (V g)‖ := by
          rw [← map_add, sub_add_cancel]
    _ ≤ ‖invU j (v - V g)‖ + ‖invU j (V g)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt hvg) h2
    _ = ε := add_halves ε

private lemma T_strong_conv (v : H) : Tendsto (fun j : ℕ => T j v) atTop (nhds v) := by
  have hsub : (fun j : ℕ => T j v) = fun j : ℕ => v - invU j v := by
    ext j
    rw [T_eq_one_sub j]
    rfl
  rw [hsub]
  simpa using tendsto_const_nhds.sub (invU_tendsto_zero v)

end MO296946

theorem OMA.solution : type_of% @OMA.S_mo_296946.main := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact ⟨MO296946.H, inferInstance, inferInstance, inferInstance, inferInstance,
    MO296946.not_finiteDimensional_H, MO296946.T, MO296946.T_isCompact,
    MO296946.T_quasinilpotent, MO296946.T_comm, MO296946.T_strong_conv⟩
