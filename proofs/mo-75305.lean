import OMAStatements.S_mo_75305

namespace OMA.S_mo_75305

open MeasureTheory Set Filter
open scoped ENNReal

private lemma integrableOn_of_setIntegral_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {f : X → ℝ} (hpos : 0 < ∫ x in s, f x ∂μ) : IntegrableOn f s μ := by
  by_contra h
  unfold IntegrableOn at h
  rw [integral_undef h] at hpos
  exact lt_irrefl 0 hpos

private lemma integrableOn_of_nonneg_of_lintegral_lt_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {f : X → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.restrict s))
    (hf_nonneg : ∀ᵐ x ∂(μ.restrict s), 0 ≤ f x)
    (hf_lt : (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ) < ⊤) :
    IntegrableOn f s μ := by
  refine ⟨hf_meas, ?_⟩
  rw [HasFiniteIntegral]
  have h_eq : (fun x => ‖f x‖ₑ) =ᵐ[μ.restrict s] (fun x => ENNReal.ofReal (f x)) := by
    filter_upwards [hf_nonneg] with x hx
    exact Real.enorm_of_nonneg hx
  rw [lintegral_congr_ae h_eq]
  exact hf_lt

private lemma lintegral_image_coord {n : ℕ} {S : Set (Fin n → ℝ)} {U : Set ℝ}
    {φ φ' : ℝ → ℝ} (hS : MeasurableSet S)
    (hU : ∀ x ∈ S, ∀ i, x i ∈ U)
    (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hφ_inj : InjOn φ U)
    (f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ y in (fun x i => φ (x i)) '' S, f y =
      ∫⁻ x in S, ENNReal.ofReal |∏ i : Fin n, φ' (x i)| * f (fun i => φ (x i)) := by
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => φ (x i)
  let L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun x =>
    ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' (x i))).comp
        (ContinuousLinearMap.proj i)
  have hF' : ∀ x ∈ S, HasFDerivWithinAt F (L x) S x := by
    intro x hx
    refine (hasFDerivAt_pi.2 fun i => ?_).hasFDerivWithinAt
    exact (hφ (x i) (hU x hx i)).hasFDerivAt.comp x (hasFDerivAt_apply i x)
  have hFinj : InjOn F S := by
    intro x hx y hy hxy
    ext i
    exact hφ_inj (hU x hx i) (hU y hy i) (congr_fun hxy i)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hF' hFinj f]
  refine setLIntegral_congr_fun hS (fun x _ => ?_)
  have hdet : (L x).det = ∏ i : Fin n, φ' (x i) := by
    change (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' (x i))).comp
        (ContinuousLinearMap.proj i)).det = _
    rw [ContinuousLinearMap.det_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.det_smulRight]
    simp
  rw [hdet]

private lemma lintegral_image_one_dim {S : Set ℝ} {φ φ' : ℝ → ℝ}
    (hS : MeasurableSet S)
    (hφ : ∀ t ∈ S, HasDerivAt φ (φ' t) t)
    (hφ_inj : InjOn φ S)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in φ '' S, f y = ∫⁻ t in S, ENNReal.ofReal |φ' t| * f (φ t) := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' t)
  have hF' : ∀ t ∈ S, HasFDerivWithinAt φ (L t) S t := fun t ht =>
    (hφ t ht).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hF' hφ_inj f]
  refine setLIntegral_congr_fun hS (fun t _ => ?_)
  have hdet : (L t).det = φ' t := by
    change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' t)).det = φ' t
    rw [ContinuousLinearMap.det_smulRight]
    simp
  rw [hdet]

private lemma prod_add_nat_mul_gamma {p : ℝ} (hp : 0 < p) :
    ∀ n : ℕ, (∏ i ∈ Finset.range n, (p + (i : ℝ))) * Real.Gamma p = Real.Gamma (p + n)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (p + (n : ℝ)) (Real.Gamma p),
      ← mul_assoc, prod_add_nat_mul_gamma hp n]
    have hpn : p + (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpn, mul_comm]

private lemma lintegral_rpow_mul_exp_neg_mul {q S : ℝ} (hq : -1 < q) (hS : 0 < S) :
    ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ q * Real.exp (-w * S)) =
      ENNReal.ofReal (S ^ (-(q + 1)) * Real.Gamma (q + 1)) := by
  have h_eq : ∫ w in Ioi (0 : ℝ), w ^ q * Real.exp (-w * S) =
      S ^ (-(q + 1)) * Real.Gamma (q + 1) := by
    have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := q) (b := S) zero_lt_one hq hS
    simp only [Real.rpow_one, div_one, mul_one] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi (fun w _ => ?_)
    ring_nf
  have hpos : 0 < ∫ w in Ioi (0 : ℝ), w ^ q * Real.exp (-w * S) := by
    rw [h_eq]
    have hg : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hint := integrableOn_of_setIntegral_pos hpos
  have hnonneg : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ w ^ q * Real.exp (-w * S) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hw) q) (Real.exp_pos _).le
  rw [← h_eq, ofReal_integral_eq_lintegral_ofReal hint hnonneg]

private lemma lintegral_Ioo_rpow_sub_one {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    ∫⁻ w in Ioo (0 : ℝ) R, ENNReal.ofReal (w ^ (p - 1)) = ENNReal.ofReal (R ^ p / p) := by
  have h_eq : ∫ w in Ioo (0 : ℝ) R, w ^ (p - 1) = R ^ p / p := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
    rw [integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  have hpos : 0 < ∫ w in Ioo (0 : ℝ) R, w ^ (p - 1) := by
    rw [h_eq]
    positivity
  have hint := integrableOn_of_setIntegral_pos hpos
  have hnonneg : ∀ᵐ w ∂(volume.restrict (Ioo (0 : ℝ) R)), 0 ≤ w ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact Real.rpow_nonneg hw.1.le (p - 1)
  rw [← h_eq, ofReal_integral_eq_lintegral_ofReal hint hnonneg]

private noncomputable def hDensity (p t : ℝ) : ℝ :=
  (-Real.log t) ^ p / Real.Gamma (p + 1)

private lemma hDensity_pos {p t : ℝ} (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < hDensity p t := by
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have hgam : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact div_pos (Real.rpow_pos_of_pos hlog p) hgam

private lemma lintegral_hDensity_eq_one {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (hDensity p t) = 1 := by
  have hgam : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h_img : (fun t => -Real.log t) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext e
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact neg_pos.mpr (Real.log_neg ht0 ht1)
    · intro he
      refine ⟨Real.exp (-e), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)⟩, ?_⟩
      simp
  have h_core : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log t) ^ p) =
      ENNReal.ofReal (Real.Gamma (p + 1)) := by
    have h_trans := lintegral_image_one_dim (S := Ioo (0 : ℝ) 1)
      (φ := fun t => -Real.log t) (φ' := fun t => -t⁻¹)
      measurableSet_Ioo
      (fun t ht => (Real.hasDerivAt_log ht.1.ne').neg)
      (fun a ha b hb hab => by
        have hab' : Real.log a = Real.log b := neg_inj.mp hab
        exact Real.log_injOn_pos ha.1 hb.1 hab')
      (fun e => ENNReal.ofReal (e ^ p * Real.exp (-e)))
    have hl1 := lintegral_rpow_mul_exp_neg_mul (q := p) (S := 1) (by linarith) zero_lt_one
    simp only [mul_one, Real.one_rpow, one_mul] at hl1
    rw [h_img, hl1] at h_trans
    rw [h_trans]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    rw [abs_neg, abs_of_pos (inv_pos.mpr ht0), ← ENNReal.ofReal_mul (inv_nonneg.mpr ht0.le)]
    congr 1
    rw [neg_neg, Real.exp_log ht0, mul_left_comm, inv_mul_cancel₀ ht0.ne', mul_one]
  calc
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (hDensity p t)
        = ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.Gamma (p + 1))⁻¹ * ENNReal.ofReal ((-Real.log t) ^ p) := by
          refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hgam.le), hDensity, div_eq_inv_mul]
    _ = ENNReal.ofReal (Real.Gamma (p + 1))⁻¹ *
          ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log t) ^ p) := by
          rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
    _ = ENNReal.ofReal (Real.Gamma (p + 1))⁻¹ * ENNReal.ofReal (Real.Gamma (p + 1)) := by
          rw [h_core]
    _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hgam.le), inv_mul_cancel₀ hgam.ne',
            ENNReal.ofReal_one]

private lemma integrableOn_hDensity {p : ℝ} (hp : 0 < p) :
    IntegrableOn (hDensity p) (Ioo (0 : ℝ) 1) := by
  refine integrableOn_of_nonneg_of_lintegral_lt_top ?_ ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold hDensity
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hDensity_pos hp ht).le
  · rw [lintegral_hDensity_eq_one hp]
    exact ENNReal.one_lt_top

private lemma integral_hDensity_eq_one {p : ℝ} (hp : 0 < p) :
    ∫ t in Ioo (0 : ℝ) 1, hDensity p t = 1 := by
  have hnonneg : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ hDensity p t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hDensity_pos hp ht).le
  have h := ofReal_integral_eq_lintegral_ofReal (integrableOn_hDensity hp) hnonneg
  rw [lintegral_hDensity_eq_one hp] at h
  have htr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun t ht => (hDensity_pos hp ht).le),
    ENNReal.toReal_one] at htr
  exact htr

private lemma lintegral_I_eq {n : ℕ} (hn : 2 ≤ n) {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) :
    ∫⁻ x in A n β, ENNReal.ofReal (g n α x) =
      ∫⁻ t in {t : Fin n → ℝ | ∀ i, t i ∈ Ioo 0 1},
        ENNReal.ofReal ((∑ i, hDensity (1 / α) (t i) ^ (1 / β)) ^ β) := by
  have hβ0 : 0 < β := by linarith
  let p : ℝ := 1 / α
  have hp : 0 < p := one_div_pos.mpr hα
  have hpn_pos : 0 < p / β := div_pos hp hβ0
  have hbp_pos : 0 < β / p := div_pos hβ0 hp
  let Pos : Set (Fin n → ℝ) := {u | ∀ i, 0 < u i}
  have hPos_meas : MeasurableSet Pos := by
    have h_eq : Pos = ⋂ i : Fin n, {u : Fin n → ℝ | 0 < u i} := by
      ext u; simp [Pos]
    rw [h_eq]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  let Su : Set (Fin n → ℝ) := {u | (∀ i, 0 < u i) ∧ 1 < ∑ i, u i ^ (p / β)}
  have hSu_meas : MeasurableSet Su := by
    refine hPos_meas.inter ?_
    exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).pow_const _)
  have h_img1 : (fun u i => u i ^ p) '' Su = A n β := by
    ext x
    simp only [mem_image, Su, A, mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu_pos, hu_sum⟩, rfl⟩
      refine ⟨fun i => Real.rpow_pos_of_pos (hu_pos i) p, ?_⟩
      refine lt_of_lt_of_eq hu_sum ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (hu_pos i).le]
      congr 1
      ring
    · rintro ⟨hx_pos, hx_sum⟩
      refine ⟨fun i => x i ^ α, ⟨fun i => Real.rpow_pos_of_pos (hx_pos i) α, ?_⟩, ?_⟩
      · refine lt_of_lt_of_eq hx_sum ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.rpow_mul (hx_pos i).le]
        congr 1
        dsimp [p]
        field_simp [hα.ne']
      · ext i
        rw [← Real.rpow_mul (hx_pos i).le]
        dsimp [p]
        rw [mul_one_div_cancel hα.ne', Real.rpow_one]
  have h_step1 : ∫⁻ x in A n β, ENNReal.ofReal (g n α x) =
      ∫⁻ u in Su, ENNReal.ofReal ((∏ i ∈ Finset.range n, (p + (i : ℝ))) *
        (∑ i, u i) ^ (-p - n)) := by
    rw [← h_img1]
    have htr := lintegral_image_coord (S := Su) (U := Ioi 0)
      (φ := fun t => t ^ p) (φ' := fun t => p * t ^ (p - 1))
      hSu_meas
      (fun u hu i => hu.1 i)
      (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp ht).ne'))
      (fun a ha b hb hab => (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp).injOn
        (le_of_lt (mem_Ioi.mp ha)) (le_of_lt (mem_Ioi.mp hb)) hab)
      (fun x => ENNReal.ofReal (g n α x))
    rw [htr]
    refine setLIntegral_congr_fun hSu_meas (fun u hu => ?_)
    have hu_pos : ∀ i, 0 < u i := hu.1
    have hdet_nonneg : 0 ≤ ∏ i : Fin n, p * u i ^ (p - 1) :=
      Finset.prod_nonneg fun i _ => mul_nonneg hp.le (Real.rpow_nonneg (hu_pos i).le _)
    rw [abs_of_nonneg hdet_nonneg, ← ENNReal.ofReal_mul hdet_nonneg]
    congr 1
    unfold g
    have h_sum : (∑ i : Fin n, (u i ^ p) ^ α) = ∑ i : Fin n, u i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (hu_pos i).le]
      dsimp [p]
      rw [one_div_mul_cancel hα.ne', Real.rpow_one]
    have h_prod1 : (∏ i : Fin n, u i ^ p) ^ (α - 1) = ∏ i : Fin n, u i ^ (1 - p) := by
      rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (hu_pos i).le _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (hu_pos i).le]
      congr 1
      dsimp [p]
      field_simp [hα.ne']
    have h_prod2 : (∏ i : Fin n, p * u i ^ (p - 1)) * (∏ i : Fin n, u i ^ (1 - p)) = p ^ n := by
      rw [← Finset.prod_mul_distrib]
      calc
        ∏ i : Fin n, p * u i ^ (p - 1) * u i ^ (1 - p)
            = ∏ i : Fin n, p := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [mul_assoc, ← Real.rpow_add (hu_pos i)]
              have : p - 1 + (1 - p) = 0 := by ring
              rw [this, Real.rpow_zero, mul_one]
        _ = p ^ n := by simp
    have h_pref : (∏ i ∈ Finset.range n, (1 + α * (i : ℝ))) * p ^ n =
        ∏ i ∈ Finset.range n, (p + (i : ℝ)) := by
      have hpn : p ^ n = ∏ _i ∈ Finset.range n, p := by simp
      rw [hpn, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [p]
      field_simp [hα.ne']
    rw [h_sum, h_prod1]
    calc
      (∏ i : Fin n, p * u i ^ (p - 1)) *
          ((∏ i ∈ Finset.range n, (1 + α * (i : ℝ))) * (∑ i, u i) ^ (-1 / α - n) *
            ∏ i, u i ^ (1 - p))
          = ((∏ i ∈ Finset.range n, (1 + α * (i : ℝ))) *
              ((∏ i : Fin n, p * u i ^ (p - 1)) * (∏ i, u i ^ (1 - p)))) *
              (∑ i, u i) ^ (-1 / α - n) := by ring
      _ = (∏ i ∈ Finset.range n, (p + (i : ℝ))) * (∑ i, u i) ^ (-p - n) := by
            rw [h_prod2, h_pref]
            congr 2
            dsimp [p]
            ring
  have hgam_p : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  let q_gam : ℝ := p + n - 1
  have hq_gam : -1 < q_gam := by dsimp [q_gam]; linarith
  have h_step2 : ∫⁻ u in Su, ENNReal.ofReal ((∏ i ∈ Finset.range n, (p + (i : ℝ))) *
        (∑ i, u i) ^ (-p - n)) =
      ENNReal.ofReal (Real.Gamma p)⁻¹ *
        ∫⁻ w in Ioi (0 : ℝ), ∫⁻ u in Su, ENNReal.ofReal (w ^ q_gam * Real.exp (-w * ∑ i, u i)) := by
    have h_inner : ∀ u ∈ Su,
        ENNReal.ofReal ((∏ i ∈ Finset.range n, (p + (i : ℝ))) * (∑ i, u i) ^ (-p - n)) =
          ENNReal.ofReal (Real.Gamma p)⁻¹ *
            ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ q_gam * Real.exp (-w * ∑ i, u i)) := by
      intro u hu
      have hS_pos : 0 < ∑ i : Fin n, u i := by
        exact lt_of_lt_of_le (hu.1 (⟨0, by omega⟩ : Fin n))
          (Finset.single_le_sum (fun i _ => (hu.1 i).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
      have hl := lintegral_rpow_mul_exp_neg_mul hq_gam hS_pos
      rw [hl, ← ENNReal.ofReal_mul (inv_nonneg.mpr hgam_p.le)]
      congr 1
      have hq1 : q_gam + 1 = p + n := by dsimp [q_gam]; ring
      rw [hq1, ← prod_add_nat_mul_gamma hp n]
      have h_neg : -(p + (n : ℝ)) = -p - n := by ring
      rw [h_neg]
      field_simp [hgam_p.ne']
    rw [setLIntegral_congr_fun hSu_meas h_inner]
    have hmeas_w : Measurable (fun u : Fin n → ℝ =>
        ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ q_gam * Real.exp (-w * ∑ i, u i))) := by
      change Measurable (fun u : Fin n → ℝ =>
        ∫⁻ w : ℝ, (fun x : ℝ × (Fin n → ℝ) =>
          ENNReal.ofReal (x.1 ^ q_gam * Real.exp (-x.1 * ∑ i, x.2 i))) (w, u)
          ∂(volume.restrict (Ioi (0 : ℝ))))
      exact Measurable.lintegral_prod_left' (Measurable.ennreal_ofReal
        ((measurable_fst.pow_const _).mul (Real.measurable_exp.comp
          (measurable_fst.neg.mul (Finset.measurable_sum Finset.univ
            (f := fun i (x : ℝ × (Fin n → ℝ)) => x.2 i)
            fun i _ => (measurable_pi_apply i).comp measurable_snd)))))
    rw [lintegral_const_mul _ hmeas_w]
    congr 1
    refine lintegral_lintegral_swap ?_
    refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
    exact (measurable_snd.pow_const _).mul (Real.measurable_exp.comp
      (measurable_snd.neg.mul (Finset.measurable_sum Finset.univ
        (f := fun i (x : (Fin n → ℝ) × ℝ) => x.1 i)
        fun i _ => (measurable_pi_apply i).comp measurable_fst)))
  let R : (Fin n → ℝ) → ℝ := fun e => (∑ i, e i ^ (p / β)) ^ (β / p)
  have hR_pos : ∀ e ∈ Pos, 0 < R e := fun e he => by
    have hsum : 0 < ∑ i : Fin n, e i ^ (p / β) := by
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (he (⟨0, by omega⟩ : Fin n)) _)
        (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (he i).le _)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
    exact Real.rpow_pos_of_pos hsum _
  have h_step3_inner : ∀ w ∈ Ioi (0 : ℝ),
      ∫⁻ u in Su, ENNReal.ofReal (w ^ q_gam * Real.exp (-w * ∑ i, u i)) =
        ∫⁻ e in Pos, Set.indicator {e | w < R e}
          (fun e => ENNReal.ofReal (w ^ (p - 1) * Real.exp (-∑ i, e i))) e := by
    intro w hw
    have hw_pos : 0 < w := hw
    let Se : Set (Fin n → ℝ) := Pos ∩ {e | w < R e}
    have hSe_meas : MeasurableSet Se := by
      refine hPos_meas.inter ?_
      exact measurableSet_lt measurable_const ((Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).pow_const _).pow_const _)
    have h_img_w : (fun e i => w⁻¹ * e i) '' Se = Su := by
      ext u
      simp only [mem_image, Se, Pos, Su, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨e, ⟨he_pos, he_w⟩, rfl⟩
        refine ⟨fun i => mul_pos (inv_pos.mpr hw_pos) (he_pos i), ?_⟩
        have hsum_e : (∑ i : Fin n, (w⁻¹ * e i) ^ (p / β)) =
            w ^ (-(p / β)) * ∑ i : Fin n, e i ^ (p / β) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.mul_rpow (inv_pos.mpr hw_pos).le (he_pos i).le, ← Real.rpow_neg_one,
            ← Real.rpow_mul hw_pos.le, neg_one_mul]
        rw [hsum_e]
        have he_pow : w ^ (p / β) < ∑ i : Fin n, e i ^ (p / β) := by
          have := Real.rpow_lt_rpow hw_pos.le he_w hpn_pos
          rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (he_pos i).le _),
            show (β / p) * (p / β) = 1 from by field_simp [hp.ne', hβ0.ne'], Real.rpow_one] at this
          exact this
        calc
          1 = w ^ (-(p / β)) * w ^ (p / β) := by
            rw [← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero]
          _ < w ^ (-(p / β)) * ∑ i : Fin n, e i ^ (p / β) :=
            mul_lt_mul_of_pos_left he_pow (Real.rpow_pos_of_pos hw_pos _)
      · rintro ⟨hu_pos, hu_sum⟩
        refine ⟨fun i => w * u i, ⟨fun i => mul_pos hw_pos (hu_pos i), ?_⟩, ?_⟩
        · have hsum_e : (∑ i : Fin n, (w * u i) ^ (p / β)) =
              w ^ (p / β) * ∑ i : Fin n, u i ^ (p / β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ =>
              Real.mul_rpow hw_pos.le (hu_pos i).le
          dsimp [R]
          rw [hsum_e]
          have hlt : w ^ (p / β) < w ^ (p / β) * ∑ i : Fin n, u i ^ (p / β) :=
            lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hw_pos _) hu_sum
          have := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hw_pos _).le hlt hbp_pos
          rw [← Real.rpow_mul hw_pos.le,
            show (p / β) * (β / p) = 1 from by field_simp [hp.ne', hβ0.ne'], Real.rpow_one] at this
          exact this
        · ext i
          rw [inv_mul_cancel_left₀ hw_pos.ne']
    rw [← h_img_w]
    have htr := lintegral_image_coord (S := Se) (U := Ioi 0)
      (φ := fun t => w⁻¹ * t) (φ' := fun _ => w⁻¹)
      hSe_meas
      (fun e he i => he.1 i)
      (fun t _ => by simpa using (hasDerivAt_id t).const_mul w⁻¹)
      (fun a _ b _ hab => (mul_right_inj' (inv_ne_zero hw_pos.ne')).mp hab)
      (fun u => ENNReal.ofReal (w ^ q_gam * Real.exp (-w * ∑ i, u i)))
    rw [htr]
    have h_ind : ∫⁻ e in Se, ENNReal.ofReal |∏ _i : Fin n, w⁻¹| *
          ENNReal.ofReal (w ^ q_gam * Real.exp (-w * ∑ i, w⁻¹ * e i)) =
        ∫⁻ e in Se, ENNReal.ofReal (w ^ (p - 1) * Real.exp (-∑ i, e i)) := by
      refine setLIntegral_congr_fun hSe_meas (fun e _ => ?_)
      have hdet : 0 ≤ ∏ _i : Fin n, w⁻¹ := Finset.prod_nonneg fun _ _ => (inv_pos.mpr hw_pos).le
      rw [abs_of_nonneg hdet, ← ENNReal.ofReal_mul hdet]
      congr 1
      have hprod : ∏ _i : Fin n, w⁻¹ = w ^ (-(n : ℝ)) := by
        simp [Real.rpow_neg hw_pos.le, Real.rpow_natCast]
      have hsum : -w * ∑ i : Fin n, w⁻¹ * e i = -∑ i : Fin n, e i := by
        rw [← Finset.mul_sum]
        calc
          -w * (w⁻¹ * ∑ i : Fin n, e i) = -(w * w⁻¹) * ∑ i : Fin n, e i := by ring
          _ = -∑ i : Fin n, e i := by rw [mul_inv_cancel₀ hw_pos.ne']; ring
      rw [hprod, hsum, ← mul_assoc, ← Real.rpow_add hw_pos]
      congr 2
      dsimp [q_gam]
      ring
    rw [h_ind]
    rw [← lintegral_indicator hSe_meas, ← lintegral_indicator hPos_meas]
    congr 1
    ext e
    by_cases he1 : e ∈ Pos <;> by_cases he2 : w < R e <;> simp [Se, he1, he2]
  have h_step3 :
      ENNReal.ofReal (Real.Gamma p)⁻¹ *
          ∫⁻ w in Ioi (0 : ℝ), ∫⁻ u in Su, ENNReal.ofReal (w ^ q_gam * Real.exp (-w * ∑ i, u i)) =
        ENNReal.ofReal (Real.Gamma (p + 1))⁻¹ *
          ∫⁻ e in Pos, ENNReal.ofReal ((∑ i, e i ^ (p / β)) ^ β * Real.exp (-∑ i, e i)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi h_step3_inner]
    have hmeas_swap : Measurable (Function.uncurry fun w (e : Fin n → ℝ) =>
        Set.indicator {e | w < R e}
          (fun e => ENNReal.ofReal (w ^ (p - 1) * Real.exp (-∑ i, e i))) e) := by
      have hset : MeasurableSet {p_we : ℝ × (Fin n → ℝ) | p_we.1 < R p_we.2} :=
        measurableSet_lt measurable_fst ((Finset.measurable_sum _ fun i _ =>
          ((measurable_pi_apply i).comp measurable_snd).pow_const _).pow_const _)
      have h_eq : (Function.uncurry fun w (e : Fin n → ℝ) =>
          Set.indicator {e | w < R e}
            (fun e => ENNReal.ofReal (w ^ (p - 1) * Real.exp (-∑ i, e i))) e) =
          Set.indicator {p_we : ℝ × (Fin n → ℝ) | p_we.1 < R p_we.2}
            (fun p_we => ENNReal.ofReal (p_we.1 ^ (p - 1) * Real.exp (-∑ i, p_we.2 i))) := by
        ext ⟨w, e⟩
        by_cases h : w < R e <;> simp [h]
      rw [h_eq]
      refine Measurable.indicator (Measurable.ennreal_ofReal ?_) hset
      fun_prop
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    have h_inner_e : ∀ e ∈ Pos,
        (∫⁻ w in Ioi (0 : ℝ), Set.indicator {e | w < R e}
          (fun e => ENNReal.ofReal (w ^ (p - 1) * Real.exp (-∑ i, e i))) e) =
          ENNReal.ofReal p⁻¹ *
            ENNReal.ofReal ((∑ i, e i ^ (p / β)) ^ β * Real.exp (-∑ i, e i)) := by
      intro e he
      have hRe : 0 < R e := hR_pos e he
      have h_ind_eq : ∀ w ∈ Ioi (0 : ℝ),
          Set.indicator {e | w < R e}
            (fun e => ENNReal.ofReal (w ^ (p - 1) * Real.exp (-∑ i, e i))) e =
            Set.indicator (Ioo 0 (R e))
              (fun w => ENNReal.ofReal (Real.exp (-∑ i, e i)) * ENNReal.ofReal (w ^ (p - 1))) w := by
        intro w hw
        by_cases h : w < R e
        · simp [h, mem_Ioo.mpr ⟨hw, h⟩, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        · have hnot : w ∉ Ioo 0 (R e) := fun hmem => h hmem.2
          simp [h, hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioi h_ind_eq]
      rw [lintegral_indicator₀ measurableSet_Ioo.nullMeasurableSet]
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
      rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
      rw [lintegral_Ioo_rpow_sub_one hp hRe]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
      congr 1
      have hRp : R e ^ p = (∑ i, e i ^ (p / β)) ^ β := by
        dsimp [R]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (he i).le _),
          div_mul_cancel₀ _ hp.ne']
      rw [hRp, div_eq_inv_mul]
      ring
    rw [setLIntegral_congr_fun hPos_meas h_inner_e]
    rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hgam_p.le)]
    congr 2
    rw [Real.Gamma_add_one hp.ne', mul_inv, mul_comm]
  let Cube : Set (Fin n → ℝ) := {t | ∀ i, t i ∈ Ioo 0 1}
  have hCube_meas : MeasurableSet Cube := by
    have h_eq : Cube = ⋂ i : Fin n, {t : Fin n → ℝ | t i ∈ Ioo 0 1} := by
      ext t; simp [Cube]
    rw [h_eq]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)
  have h_img4 : (fun t i => -Real.log (t i)) '' Cube = Pos := by
    ext e
    simp only [mem_image, Cube, Pos, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩ i
      exact neg_pos.mpr (Real.log_neg (ht i).1 (ht i).2)
    · intro he
      refine ⟨fun i => Real.exp (-e i), fun i =>
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (he i))⟩, ?_⟩
      ext i
      simp
  have h_step4 :
      ENNReal.ofReal (Real.Gamma (p + 1))⁻¹ *
          ∫⁻ e in Pos, ENNReal.ofReal ((∑ i, e i ^ (p / β)) ^ β * Real.exp (-∑ i, e i)) =
        ∫⁻ t in Cube, ENNReal.ofReal ((∑ i, hDensity p (t i) ^ (1 / β)) ^ β) := by
    rw [← h_img4]
    have htr := lintegral_image_coord (S := Cube) (U := Ioo 0 1)
      (φ := fun s => -Real.log s) (φ' := fun s => -s⁻¹)
      hCube_meas
      (fun t ht i => ht i)
      (fun s hs => (Real.hasDerivAt_log hs.1.ne').neg)
      (fun a ha b hb hab => Real.log_injOn_pos ha.1 hb.1 (neg_inj.mp hab))
      (fun e => ENNReal.ofReal ((∑ i, e i ^ (p / β)) ^ β * Real.exp (-∑ i, e i)))
    rw [htr]
    have hgam_p1 : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [← lintegral_const_mul _ (by
      refine Measurable.mul (Measurable.ennreal_ofReal (by fun_prop))
        (Measurable.ennreal_ofReal (by fun_prop)))]
    refine setLIntegral_congr_fun hCube_meas (fun t ht => ?_)
    have hdet : |∏ i : Fin n, -(t i)⁻¹| = ∏ i : Fin n, (t i)⁻¹ := by
      rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [abs_neg, abs_of_pos (inv_pos.mpr (ht i).1)]
    have hexp : Real.exp (-∑ i : Fin n, (-Real.log (t i))) = ∏ i : Fin n, t i := by
      simp only [Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => Real.exp_log (ht i).1
    have hprod_inv : (∏ i : Fin n, (t i)⁻¹) * (∏ i : Fin n, t i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i).1.ne'
    have hdet_nonneg : 0 ≤ ∏ i : Fin n, (t i)⁻¹ :=
      Finset.prod_nonneg fun i _ => (inv_pos.mpr (ht i).1).le
    rw [hdet, hexp, ← ENNReal.ofReal_mul hdet_nonneg, ← ENNReal.ofReal_mul (inv_nonneg.mpr hgam_p1.le)]
    congr 1
    calc
      (Real.Gamma (p + 1))⁻¹ * ((∏ i : Fin n, (t i)⁻¹) *
          ((∑ i, (-Real.log (t i)) ^ (p / β)) ^ β * ∏ i : Fin n, t i))
          = (Real.Gamma (p + 1))⁻¹ * (((∏ i : Fin n, (t i)⁻¹) * (∏ i : Fin n, t i)) *
              (∑ i, (-Real.log (t i)) ^ (p / β)) ^ β) := by ring
      _ = (Real.Gamma (p + 1))⁻¹ * (∑ i, (-Real.log (t i)) ^ (p / β)) ^ β := by
            rw [hprod_inv, one_mul]
      _ = (∑ i, hDensity p (t i) ^ (1 / β)) ^ β := by
            have hterm : ∀ i : Fin n, hDensity p (t i) ^ (1 / β) =
                (Real.Gamma (p + 1)) ^ (-(1 / β)) * (-Real.log (t i)) ^ (p / β) := by
              intro i
              have hlog : 0 ≤ -Real.log (t i) := (neg_pos.mpr (Real.log_neg (ht i).1 (ht i).2)).le
              dsimp [hDensity]
              rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hlog p) (inv_nonneg.mpr hgam_p1.le),
                ← Real.rpow_mul hlog, ← Real.rpow_neg_one, ← Real.rpow_mul hgam_p1.le,
                neg_one_mul, mul_comm]
              congr 2
              ring
            simp_rw [hterm, ← Finset.mul_sum]
            rw [Real.mul_rpow (Real.rpow_nonneg hgam_p1.le _)
              (Finset.sum_nonneg fun i _ => Real.rpow_nonneg
                (neg_pos.mpr (Real.log_neg (ht i).1 (ht i).2)).le _),
              ← Real.rpow_mul hgam_p1.le, neg_mul, one_div_mul_cancel hβ0.ne',
              Real.rpow_neg_one]
  rw [h_step1, h_step2, h_step3, h_step4]

private lemma integrableOn_cube_sum_rpow {m : ℕ} {β : ℝ} (hβ : 1 < β)
    (f : Fin (m + 1) → ℝ → ℝ)
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nonneg : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f i t)
    (hf_int : ∀ i, IntegrableOn (f i) (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun t : Fin (m + 1) → ℝ => (∑ i, f i (t i) ^ (1 / β)) ^ β)
      {t | ∀ i, t i ∈ Ioo 0 1} := by
  have hβ0 : 0 < β := by linarith
  let Cube : Set (Fin (m + 1) → ℝ) := {t | ∀ i, t i ∈ Ioo 0 1}
  have hCube_meas : MeasurableSet Cube := by
    have h_eq : Cube = ⋂ i : Fin (m + 1), {t : Fin (m + 1) → ℝ | t i ∈ Ioo 0 1} := by
      ext t; simp [Cube]
    rw [h_eq]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)
  have h_le : ∀ t ∈ Cube, (∑ i, f i (t i) ^ (1 / β)) ^ β ≤
      ((m + 1 : ℝ) ^ β) * ∑ i, f i (t i) := by
    intro t ht
    have hnonneg_i : ∀ i : Fin (m + 1), 0 ≤ f i (t i) ^ (1 / β) := fun i =>
      Real.rpow_nonneg (hf_nonneg i (t i) (ht i)) _
    have hex : ∃ i₀ ∈ Finset.univ, ∀ i ∈ Finset.univ,
        f i (t i) ^ (1 / β) ≤ f i₀ (t i₀) ^ (1 / β) :=
      Finset.exists_max_image Finset.univ (fun i => f i (t i) ^ (1 / β)) ⟨0, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := hex
    have hsum_le : ∑ i : Fin (m + 1), f i (t i) ^ (1 / β) ≤ (m + 1 : ℝ) * f i₀ (t i₀) ^ (1 / β) := by
      calc
        ∑ i : Fin (m + 1), f i (t i) ^ (1 / β)
            ≤ ∑ _i : Fin (m + 1), f i₀ (t i₀) ^ (1 / β) :=
              Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ i)
        _ = (m + 1 : ℝ) * f i₀ (t i₀) ^ (1 / β) := by simp
    have hpow_le : (∑ i : Fin (m + 1), f i (t i) ^ (1 / β)) ^ β ≤
        ((m + 1 : ℝ) * f i₀ (t i₀) ^ (1 / β)) ^ β :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hnonneg_i i) hsum_le hβ0.le
    rw [Real.mul_rpow (by positivity) (hnonneg_i i₀),
      ← Real.rpow_mul (hf_nonneg i₀ (t i₀) (ht i₀)), one_div_mul_cancel hβ0.ne',
      Real.rpow_one] at hpow_le
    refine hpow_le.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) β))
    exact Finset.single_le_sum (fun i _ => hf_nonneg i (t i) (ht i)) (Finset.mem_univ i₀)
  have h_dom_int : IntegrableOn (fun t : Fin (m + 1) → ℝ => ((m + 1 : ℝ) ^ β) * ∑ i, f i (t i))
      Cube := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun i _ => ?_
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let Cube' : Set (Fin m → ℝ) := {t' | ∀ j, t' j ∈ Ioo 0 1}
    have hCube'_meas : MeasurableSet Cube' := by
      have h_eq : Cube' = ⋂ j : Fin m, {t' : Fin m → ℝ | t' j ∈ Ioo 0 1} := by
        ext t'; simp [Cube']
      rw [h_eq]
      exact MeasurableSet.iInter fun j => measurableSet_Ioo.preimage (measurable_pi_apply j)
    have himg : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Cube') = Cube := by
      ext t
      simp only [mem_preimage, mem_prod, mem_Ioo, Cube', Cube, mem_ofPred_eq, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨ht0, ht'⟩ j
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
        · exact ht0
        · exact ht' k
      · intro ht
        exact ⟨ht i, fun k => ht (i.succAbove k)⟩
    have hpre : e.symm ⁻¹' Cube = Ioo (0 : ℝ) 1 ×ˢ Cube' := by
      ext x
      rw [mem_preimage, ← himg, mem_preimage, e.apply_symm_apply]
    have h_cube'_fin : volume Cube' < ⊤ := by
      have h_eq_pi : Cube' = Set.pi Set.univ (fun _ => Ioo (0 : ℝ) 1) := by
        ext t'; simp [Cube']
      rw [h_eq_pi, volume_pi, Measure.pi_pi]
      simp
    have h_prod_int : IntegrableOn (fun x : ℝ × (Fin m → ℝ) => f i x.1 * (1 : ℝ))
        (Ioo 0 1 ×ˢ Cube') := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Integrable.mul_prod (hf_int i) (integrableOn_const (C := (1 : ℝ)) (hs := h_cube'_fin.ne))
    have h_prod_int' : IntegrableOn (fun x : ℝ × (Fin m → ℝ) => f i ((e.symm x) i))
        (e.symm ⁻¹' Cube) := by
      rw [hpre]
      convert h_prod_int using 2 with ⟨s, t'⟩
      simp [e]
    exact (mp.symm.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)
      (f := fun t => f i (t i)) (s := Cube)).mp h_prod_int'
  refine h_dom_int.mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    exact ((Finset.measurable_sum _ fun i _ => (hf_meas i).comp (measurable_pi_apply i) |>.pow_const _).pow_const _)
  · filter_upwards [ae_restrict_mem hCube_meas] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (hf_nonneg i (t i) (ht i)) _) _)]
    exact h_le t ht

private lemma I_eq_cube_integral {n : ℕ} (hn : 2 ≤ n) {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) :
    I n β α = ∫ t in {t : Fin n → ℝ | ∀ i, t i ∈ Ioo 0 1},
      (∑ i, hDensity (1 / α) (t i) ^ (1 / β)) ^ β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  let Cube : Set (Fin (m + 1) → ℝ) := {t | ∀ i, t i ∈ Ioo 0 1}
  have hint_cube : IntegrableOn (fun t : Fin (m + 1) → ℝ =>
      (∑ i, hDensity (1 / α) (t i) ^ (1 / β)) ^ β) Cube :=
    integrableOn_cube_sum_rpow hβ (fun _ => hDensity (1 / α))
      (fun _ => by unfold hDensity; fun_prop)
      (fun _ t ht => (hDensity_pos hp ht).le)
      (fun _ => integrableOn_hDensity hp)
  have hCube_meas : MeasurableSet Cube := by
    have h_eq : Cube = ⋂ i : Fin (m + 1), {t : Fin (m + 1) → ℝ | t i ∈ Ioo 0 1} := by
      ext t; simp [Cube]
    rw [h_eq]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)
  have hnonneg_cube : ∀ᵐ t ∂(volume.restrict Cube),
      0 ≤ (∑ i, hDensity (1 / α) (t i) ^ (1 / β)) ^ β := by
    filter_upwards [ae_restrict_mem hCube_meas] with t ht
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (hDensity_pos hp (ht i)).le _) _
  have hl_lt : (∫⁻ x in A (m + 1) β, ENNReal.ofReal (g (m + 1) α x)) < ⊤ := by
    rw [lintegral_I_eq hn hβ hα, ← ofReal_integral_eq_lintegral_ofReal hint_cube hnonneg_cube]
    exact ENNReal.ofReal_lt_top
  have hA_meas : MeasurableSet (A (m + 1) β) := by
    let Pos : Set (Fin (m + 1) → ℝ) := {x | ∀ i, 0 < x i}
    have hPos : MeasurableSet Pos := by
      have h_eq : Pos = ⋂ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | 0 < x i} := by
        ext x; simp [Pos]
      rw [h_eq]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    exact hPos.inter (measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).pow_const _))
  have hg_meas : AEStronglyMeasurable (g (m + 1) α) (volume.restrict (A (m + 1) β)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold g
    fun_prop
  have hg_nonneg : ∀ᵐ x ∂(volume.restrict (A (m + 1) β)), 0 ≤ g (m + 1) α x := by
    filter_upwards [ae_restrict_mem hA_meas] with x hx
    unfold g
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact Finset.prod_nonneg fun i _ => by positivity
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (hx.1 i).le _) _
    · exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hx.1 i).le) _
  have hint_A := integrableOn_of_nonneg_of_lintegral_lt_top hg_meas hg_nonneg hl_lt
  have hl_eq := lintegral_I_eq hn hβ hα
  rw [← ofReal_integral_eq_lintegral_ofReal hint_A hg_nonneg,
    ← ofReal_integral_eq_lintegral_ofReal hint_cube hnonneg_cube] at hl_eq
  have h_nonneg_I : 0 ≤ ∫ x in A (m + 1) β, g (m + 1) α x :=
    setIntegral_nonneg hA_meas fun x hx => by
      unfold g
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_
      · exact Finset.prod_nonneg fun i _ => by positivity
      · exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx.1 i).le _) _
      · exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hx.1 i).le) _
  have h_nonneg_C : 0 ≤ ∫ t in Cube, (∑ i, hDensity (1 / α) (t i) ^ (1 / β)) ^ β :=
    setIntegral_nonneg hCube_meas fun t ht => Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (hDensity_pos hp (ht i)).le _) _
  exact (ENNReal.ofReal_eq_ofReal_iff h_nonneg_I h_nonneg_C).mp hl_eq

private lemma one_dim_cut_lt {p₂ p₁ β c : ℝ}
    (hp₂ : 0 < p₂) (hp : p₂ < p₁) (hβ : 1 < β) (hc : 0 < c) :
    ∫ t in Ioo (0 : ℝ) 1, (hDensity p₁ t ^ (1 / β) + c) ^ β <
      ∫ t in Ioo (0 : ℝ) 1, (hDensity p₂ t ^ (1 / β) + c) ^ β := by
  have hp₁ : 0 < p₁ := lt_trans hp₂ hp
  have hβ0 : 0 < β := by linarith
  have hgam₁ : 0 < Real.Gamma (p₁ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgam₂ : 0 < Real.Gamma (p₂ + 1) := Real.Gamma_pos_of_pos (by linarith)
  let ℓ₀ : ℝ := (Real.Gamma (p₁ + 1) / Real.Gamma (p₂ + 1)) ^ (1 / (p₁ - p₂))
  have hℓ₀ : 0 < ℓ₀ := Real.rpow_pos_of_pos (div_pos hgam₁ hgam₂) _
  let t₀ : ℝ := Real.exp (-ℓ₀)
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hℓ₀)⟩
  have h_log_t₀ : -Real.log t₀ = ℓ₀ := by simp [t₀]
  have hu₀_eq : hDensity p₁ t₀ = hDensity p₂ t₀ := by
    dsimp [hDensity]
    rw [h_log_t₀]
    have hpow : ℓ₀ ^ (p₁ - p₂) = Real.Gamma (p₁ + 1) / Real.Gamma (p₂ + 1) := by
      dsimp [ℓ₀]
      rw [← Real.rpow_mul (div_pos hgam₁ hgam₂).le, one_div_mul_cancel (sub_ne_zero.mpr hp.ne'),
        Real.rpow_one]
    rw [div_eq_div_iff hgam₁.ne' hgam₂.ne']
    calc
      ℓ₀ ^ p₁ * Real.Gamma (p₂ + 1)
          = (ℓ₀ ^ (p₁ - p₂) * ℓ₀ ^ p₂) * Real.Gamma (p₂ + 1) := by
            rw [← Real.rpow_add hℓ₀, sub_add_cancel]
      _ = ℓ₀ ^ p₂ * Real.Gamma (p₁ + 1) := by
            rw [hpow]
            field_simp [hgam₂.ne']
  let u₀ : ℝ := hDensity p₂ t₀
  have hu₀_pos : 0 < u₀ := hDensity_pos hp₂ ht₀_mem
  let f : ℝ → ℝ := fun u => (u ^ (1 / β) + c) ^ β
  let f' : ℝ → ℝ := fun u => (1 + c * u ^ (-(1 / β))) ^ (β - 1)
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (f' u) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have h1 : HasDerivAt (fun x => x ^ (1 / β) + c) ((1 / β) * u ^ (1 / β - 1)) u := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).add_const c
    have hbase : u ^ (1 / β) + c ≠ 0 := by positivity
    have h2 := h1.rpow_const (p := β) (Or.inl hbase)
    convert h2 using 1
    dsimp [f']
    have h_alg : (1 + c * u ^ (-(1 / β))) ^ (β - 1) =
        ((u ^ (1 / β) + c) * u ^ (-(1 / β))) ^ (β - 1) := by
      congr 1
      rw [add_mul, ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
    rw [h_alg, Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le _),
      ← Real.rpow_mul hu_pos.le]
    have hexp : -(1 / β) * (β - 1) = 1 / β - 1 := by
      field_simp [hβ0.ne']
      ring
    rw [hexp]
    have hβc : β * (1 / β) = 1 := mul_one_div_cancel hβ0.ne'
    calc
      (u ^ (1 / β) + c) ^ (β - 1) * u ^ (1 / β - 1)
          = (β * (1 / β)) * ((u ^ (1 / β) + c) ^ (β - 1) * u ^ (1 / β - 1)) := by
            rw [hβc, one_mul]
      _ = (u ^ (1 / β) + c) ^ (β - 1) * β * (1 / β * u ^ (1 / β - 1)) := by ring
      _ = 1 / β * u ^ (1 / β - 1) * β * (u ^ (1 / β) + c) ^ (β - 1) := by ring
  have hf'_anti : StrictAntiOn f' (Ioi (0 : ℝ)) := by
    intro u hu v hv huv
    dsimp [f']
    have hv0 : 0 < v := hv
    have hpow : v ^ (-(1 / β)) < u ^ (-(1 / β)) :=
      Real.rpow_lt_rpow_of_neg hu huv (neg_lt_zero.mpr (one_div_pos.mpr hβ0))
    have hadd : 1 + c * v ^ (-(1 / β)) < 1 + c * u ^ (-(1 / β)) := by linarith [mul_lt_mul_of_pos_left hpow hc]
    exact Real.rpow_lt_rpow (by positivity) hadd (sub_pos.mpr hβ)
  have h_ptwise : ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ t₀ →
      f' u₀ * (hDensity p₂ t - hDensity p₁ t) < f (hDensity p₂ t) - f (hDensity p₁ t) := by
    intro t ht hne
    have hlog_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
    have h1_pos : 0 < hDensity p₁ t := hDensity_pos hp₁ ht
    have h2_pos : 0 < hDensity p₂ t := hDensity_pos hp₂ ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlog_gt : ℓ₀ < -Real.log t := by
        rw [← h_log_t₀]
        exact neg_lt_neg (Real.log_lt_log ht.1 hlt)
      have h_u2 : u₀ < hDensity p₂ t := by
        dsimp [u₀, hDensity]
        rw [h_log_t₀]
        exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hℓ₀.le hlog_gt hp₂) hgam₂
      have h_12 : hDensity p₂ t < hDensity p₁ t := by
        have hpow : ℓ₀ ^ (p₁ - p₂) < (-Real.log t) ^ (p₁ - p₂) :=
          Real.rpow_lt_rpow hℓ₀.le hlog_gt (sub_pos.mpr hp)
        have hratio : Real.Gamma (p₁ + 1) / Real.Gamma (p₂ + 1) < (-Real.log t) ^ (p₁ - p₂) := by
          refine lt_of_eq_of_lt ?_ hpow
          dsimp [ℓ₀]
          rw [← Real.rpow_mul (div_pos hgam₁ hgam₂).le, one_div_mul_cancel (sub_ne_zero.mpr hp.ne'),
            Real.rpow_one]
        have hmul : Real.Gamma (p₁ + 1) * (-Real.log t) ^ p₂ <
            Real.Gamma (p₂ + 1) * (-Real.log t) ^ p₁ := by
          have := mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hlog_pos p₂)
          rw [← Real.rpow_add hlog_pos, sub_add_cancel] at this
          have := mul_lt_mul_of_pos_left this hgam₂
          rw [← mul_assoc, mul_div_cancel₀ _ hgam₂.ne'] at this
          exact this
        dsimp [hDensity]
        rwa [div_lt_div_iff₀ hgam₂ hgam₁, mul_comm ((-Real.log t) ^ p₂), mul_comm ((-Real.log t) ^ p₁)]
      have hmvt := exists_hasDerivAt_eq_slope f f' h_12
        (fun x hx => (hf_deriv x (lt_of_lt_of_le h2_pos hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hf_deriv x (lt_trans h2_pos hx.1))
      obtain ⟨ξ, hξ, hslope⟩ := hmvt
      have hf'ξ : f' ξ < f' u₀ := hf'_anti hu₀_pos (lt_trans h2_pos hξ.1) (lt_trans h_u2 hξ.1)
      have hdiff_neg : hDensity p₂ t - hDensity p₁ t < 0 := sub_neg.mpr h_12
      rw [eq_div_iff (sub_ne_zero.mpr h_12.ne')] at hslope
      have hlt_mul : f (hDensity p₁ t) - f (hDensity p₂ t) <
          f' u₀ * (hDensity p₁ t - hDensity p₂ t) := by
        rw [← hslope]
        exact mul_lt_mul_of_pos_right hf'ξ (sub_pos.mpr h_12)
      linarith
    · have hlog_lt : -Real.log t < ℓ₀ := by
        rw [← h_log_t₀]
        exact neg_lt_neg (Real.log_lt_log ht₀_mem.1 hgt)
      have h_u2 : hDensity p₂ t < u₀ := by
        dsimp [u₀, hDensity]
        rw [h_log_t₀]
        exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hlog_pos.le hlog_lt hp₂) hgam₂
      have h_12 : hDensity p₁ t < hDensity p₂ t := by
        have hpow : (-Real.log t) ^ (p₁ - p₂) < ℓ₀ ^ (p₁ - p₂) :=
          Real.rpow_lt_rpow hlog_pos.le hlog_lt (sub_pos.mpr hp)
        have hratio : (-Real.log t) ^ (p₁ - p₂) < Real.Gamma (p₁ + 1) / Real.Gamma (p₂ + 1) := by
          refine lt_of_lt_of_eq hpow ?_
          dsimp [ℓ₀]
          rw [← Real.rpow_mul (div_pos hgam₁ hgam₂).le, one_div_mul_cancel (sub_ne_zero.mpr hp.ne'),
            Real.rpow_one]
        have hmul : Real.Gamma (p₂ + 1) * (-Real.log t) ^ p₁ <
            Real.Gamma (p₁ + 1) * (-Real.log t) ^ p₂ := by
          have := mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hlog_pos p₂)
          rw [← Real.rpow_add hlog_pos, sub_add_cancel] at this
          have := mul_lt_mul_of_pos_left this hgam₂
          rw [← mul_assoc, mul_div_cancel₀ _ hgam₂.ne'] at this
          exact this
        dsimp [hDensity]
        rwa [div_lt_div_iff₀ hgam₁ hgam₂, mul_comm ((-Real.log t) ^ p₁), mul_comm ((-Real.log t) ^ p₂)]
      have hmvt := exists_hasDerivAt_eq_slope f f' h_12
        (fun x hx => (hf_deriv x (lt_of_lt_of_le h1_pos hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hf_deriv x (lt_trans h1_pos hx.1))
      obtain ⟨ξ, hξ, hslope⟩ := hmvt
      have hf'ξ : f' u₀ < f' ξ := hf'_anti (lt_trans h1_pos hξ.1) hu₀_pos (lt_trans hξ.2 h_u2)
      rw [eq_div_iff (sub_ne_zero.mpr h_12.ne')] at hslope
      rw [← hslope]
      exact mul_lt_mul_of_pos_right hf'ξ (sub_pos.mpr h_12)
  have hint_f : ∀ p, 0 < p → IntegrableOn (fun t => f (hDensity p t)) (Ioo (0 : ℝ) 1) := by
    intro q hq
    have h_dom : ∀ t ∈ Ioo (0 : ℝ) 1, f (hDensity q t) ≤ (2 : ℝ) ^ β * (hDensity q t + c ^ β) := by
      intro t ht
      have hq_nonneg : 0 ≤ hDensity q t ^ (1 / β) := Real.rpow_nonneg (hDensity_pos hq ht).le _
      have hmax : hDensity q t ^ (1 / β) + c ≤ 2 * max (hDensity q t ^ (1 / β)) c := by
        linarith [le_max_left (hDensity q t ^ (1 / β)) c, le_max_right (hDensity q t ^ (1 / β)) c]
      have hpow : (hDensity q t ^ (1 / β) + c) ^ β ≤ (2 * max (hDensity q t ^ (1 / β)) c) ^ β :=
        Real.rpow_le_rpow (add_nonneg hq_nonneg hc.le) hmax hβ0.le
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_right hc.le)] at hpow
      refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_total (hDensity q t ^ (1 / β)) c with hle | hge
      · rw [max_eq_right hle]
        linarith [hDensity_pos hq ht]
      · rw [max_eq_left hge, ← Real.rpow_mul (hDensity_pos hq ht).le,
          one_div_mul_cancel hβ0.ne', Real.rpow_one]
        linarith [Real.rpow_pos_of_pos hc β]
    have hfin : volume (Ioo (0 : ℝ) 1) < ⊤ := by simp
    have hdom_int : IntegrableOn (fun t => (2 : ℝ) ^ β * (hDensity q t + c ^ β)) (Ioo 0 1) :=
      ((integrableOn_hDensity hq).add (integrableOn_const (hs := hfin.ne))).const_mul _
    refine hdom_int.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      dsimp [f, hDensity]
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg
        (hDensity_pos hq ht).le _) hc.le) _)]
      exact h_dom t ht
  have hint_f1 := hint_f p₁ hp₁
  have hint_f2 := hint_f p₂ hp₂
  have hint_h1 := integrableOn_hDensity hp₁
  have hint_h2 := integrableOn_hDensity hp₂
  let g₁ : ℝ → ℝ := fun t =>
    (f (hDensity p₂ t) - f (hDensity p₁ t)) - f' u₀ * (hDensity p₂ t - hDensity p₁ t)
  have hint_g1 : IntegrableOn g₁ (Ioo (0 : ℝ) 1) :=
    (hint_f2.sub hint_f1).sub ((hint_h2.sub hint_h1).const_mul _)
  have hnonneg_g1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ g₁ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases heq : t = t₀
    · subst heq
      simp [g₁, hu₀_eq]
    · exact (sub_pos.mpr (h_ptwise t ht heq)).le
  have hsup_pos : 0 < volume (Function.support g₁ ∩ Ioo (0 : ℝ) 1) := by
    have hsub : Ioo (0 : ℝ) 1 \ {t₀} ⊆ Function.support g₁ ∩ Ioo (0 : ℝ) 1 := by
      intro t ht
      refine ⟨?_, ht.1⟩
      exact ne_of_gt (sub_pos.mpr (h_ptwise t ht.1 ht.2))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff (singleton_subset_iff.mpr ht₀_mem) (measurableSet_singleton t₀).nullMeasurableSet
      (by simp)]
    simp
  have hpos_int : 0 < ∫ t in Ioo (0 : ℝ) 1, g₁ t :=
    (setIntegral_pos_iff_support_of_nonneg_ae hnonneg_g1 hint_g1).mpr hsup_pos
  have hcalc : ∫ t in Ioo (0 : ℝ) 1, g₁ t =
      (∫ t in Ioo (0 : ℝ) 1, f (hDensity p₂ t)) - ∫ t in Ioo (0 : ℝ) 1, f (hDensity p₁ t) := by
    have h1 := integral_sub hint_f2 hint_f1
    have h2 := integral_sub hint_h2 hint_h1
    have h3 : ∫ t in Ioo (0 : ℝ) 1, f' u₀ * (hDensity p₂ t - hDensity p₁ t) = 0 := by
      rw [integral_const_mul]
      change f' u₀ * ∫ t in Ioo (0 : ℝ) 1, (hDensity p₂ t - hDensity p₁ t) = 0
      rw [h2, integral_hDensity_eq_one hp₂, integral_hDensity_eq_one hp₁, sub_self, mul_zero]
    have h4 := integral_sub (hint_f2.sub hint_f1) ((hint_h2.sub hint_h1).const_mul (f' u₀))
    change ∫ t in Ioo (0 : ℝ) 1,
        (f (hDensity p₂ t) - f (hDensity p₁ t)) - f' u₀ * (hDensity p₂ t - hDensity p₁ t) =
        (∫ t in Ioo (0 : ℝ) 1, f (hDensity p₂ t) - f (hDensity p₁ t)) -
          ∫ t in Ioo (0 : ℝ) 1, f' u₀ * (hDensity p₂ t - hDensity p₁ t) at h4
    change ∫ t in Ioo (0 : ℝ) 1, f (hDensity p₂ t) - f (hDensity p₁ t) =
        (∫ t in Ioo (0 : ℝ) 1, f (hDensity p₂ t)) - ∫ t in Ioo (0 : ℝ) 1, f (hDensity p₁ t) at h1
    dsimp [g₁]
    rw [h4, h1, h3, sub_zero]
  rw [hcalc] at hpos_int
  linarith

end OMA.S_mo_75305

section
open MeasureTheory Set Filter
open OMA.S_mo_75305

theorem OMA.solution : type_of% @OMA.S_mo_75305.main := by
  intro n hn β hβ α₁ hα₁ α₂ hα₂ hα
  dsimp only
  have hα₁_pos : 0 < α₁ := hα₁
  have hα₂_pos : 0 < α₂ := hα₂
  let p₁ : ℝ := 1 / α₁
  let p₂ : ℝ := 1 / α₂
  have hp₁ : 0 < p₁ := one_div_pos.mpr hα₁_pos
  have hp₂ : 0 < p₂ := one_div_pos.mpr hα₂_pos
  have hp : p₂ < p₁ := one_div_lt_one_div_of_lt hα₁_pos hα
  rw [I_eq_cube_integral hn hβ hα₁_pos, I_eq_cube_integral hn hβ hα₂_pos]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : 1 ≤ m := by omega
  subst hm
  let Cube : Set (Fin (m + 1) → ℝ) := {t | ∀ i, t i ∈ Ioo 0 1}
  have hCube_meas : MeasurableSet Cube := by
    have h_eq : Cube = ⋂ i : Fin (m + 1), {t : Fin (m + 1) → ℝ | t i ∈ Ioo 0 1} := by
      ext t; simp [Cube]
    rw [h_eq]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i)
  let Φ : ℕ → (Fin (m + 1) → ℝ) → ℝ := fun k t =>
    (∑ i : Fin (m + 1), (if i.1 < k then hDensity p₂ (t i) else hDensity p₁ (t i)) ^ (1 / β)) ^ β
  have hΦ_int : ∀ k, IntegrableOn (Φ k) Cube := by
    intro k
    have h_int := integrableOn_cube_sum_rpow (m := m) hβ
      (fun i : Fin (m + 1) => if i.1 < k then hDensity p₂ else hDensity p₁)
      (fun i => by split_ifs <;> (unfold hDensity; fun_prop))
      (fun i t ht => by
        split_ifs
        · exact (hDensity_pos hp₂ ht).le
        · exact (hDensity_pos hp₁ ht).le)
      (fun i => by
        split_ifs
        · exact integrableOn_hDensity hp₂
        · exact integrableOn_hDensity hp₁)
    have hΦ_eq : Φ k = fun t : Fin (m + 1) → ℝ =>
        (∑ i : Fin (m + 1), (if i.1 < k then hDensity p₂ else hDensity p₁) (t i) ^ (1 / β)) ^ β := by
      ext t
      dsimp [Φ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      split_ifs <;> rfl
    rw [hΦ_eq]
    exact h_int
  have h_step : ∀ k (hk : k < m + 1), ∫ t in Cube, Φ k t < ∫ t in Cube, Φ (k + 1) t := by
    intro k hk
    let kFin : Fin (m + 1) := ⟨k, hk⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) kFin
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) kFin)
    let Cube' : Set (Fin m → ℝ) := {t' | ∀ j, t' j ∈ Ioo 0 1}
    have hCube'_meas : MeasurableSet Cube' := by
      have h_eq : Cube' = ⋂ j : Fin m, {t' : Fin m → ℝ | t' j ∈ Ioo 0 1} := by
        ext t'; simp [Cube']
      rw [h_eq]
      exact MeasurableSet.iInter fun j => measurableSet_Ioo.preimage (measurable_pi_apply j)
    have himg : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Cube') = Cube := by
      ext t
      simp only [mem_preimage, mem_prod, mem_Ioo, Cube', Cube, mem_ofPred_eq, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨ht0, ht'⟩ j
        rcases Fin.eq_self_or_eq_succAbove kFin j with rfl | ⟨l, rfl⟩
        · exact ht0
        · exact ht' l
      · intro ht
        exact ⟨ht kFin, fun l => ht (kFin.succAbove l)⟩
    let c : (Fin m → ℝ) → ℝ := fun t' =>
      ∑ j : Fin m, (if (kFin.succAbove j).1 < k then hDensity p₂ (t' j) else hDensity p₁ (t' j)) ^ (1 / β)
    have hc_pos : ∀ t' ∈ Cube', 0 < c t' := by
      intro t' ht'
      let j₀ : Fin m := ⟨0, by omega⟩
      have hterm0 : 0 < (if (kFin.succAbove j₀).1 < k then hDensity p₂ (t' j₀)
          else hDensity p₁ (t' j₀)) ^ (1 / β) := by
        split_ifs
        · exact Real.rpow_pos_of_pos (hDensity_pos hp₂ (ht' j₀)) _
        · exact Real.rpow_pos_of_pos (hDensity_pos hp₁ (ht' j₀)) _
      refine lt_of_lt_of_le hterm0 ?_
      refine Finset.single_le_sum (f := fun j : Fin m =>
        (if (kFin.succAbove j).1 < k then hDensity p₂ (t' j) else hDensity p₁ (t' j)) ^ (1 / β))
        (fun j _ => ?_) (Finset.mem_univ j₀)
      split_ifs
      · exact Real.rpow_nonneg (hDensity_pos hp₂ (ht' j)).le _
      · exact Real.rpow_nonneg (hDensity_pos hp₁ (ht' j)).le _
    have h_diff_eq : ∀ s (t' : Fin m → ℝ),
        Φ (k + 1) (e.symm (s, t')) - Φ k (e.symm (s, t')) =
          (hDensity p₂ s ^ (1 / β) + c t') ^ β - (hDensity p₁ s ^ (1 / β) + c t') ^ β := by
      intro s t'
      have hsum1 : ∑ i : Fin (m + 1),
          (if i.1 < k + 1 then hDensity p₂ (e.symm (s, t') i)
            else hDensity p₁ (e.symm (s, t') i)) ^ (1 / β) =
          hDensity p₂ s ^ (1 / β) + c t' := by
        rw [Fin.sum_univ_succAbove _ kFin]
        congr 1
        · simp [e, kFin]
        · dsimp [c]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : (kFin.succAbove j).1 ≠ k := Fin.val_ne_of_ne (Fin.succAbove_ne kFin j)
          have hlt_iff : (kFin.succAbove j).1 < k + 1 ↔ (kFin.succAbove j).1 < k := by omega
          simp [e, hlt_iff]
      have hsum0 : ∑ i : Fin (m + 1),
          (if i.1 < k then hDensity p₂ (e.symm (s, t') i)
            else hDensity p₁ (e.symm (s, t') i)) ^ (1 / β) =
          hDensity p₁ s ^ (1 / β) + c t' := by
        rw [Fin.sum_univ_succAbove _ kFin]
        congr 1
        · simp [e, kFin]
        · dsimp [c]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [e]
      dsimp [Φ]
      rw [hsum1, hsum0]
    let D : ℝ × (Fin m → ℝ) → ℝ := fun x => Φ (k + 1) (e.symm x) - Φ k (e.symm x)
    have hpre : e.symm ⁻¹' Cube = Ioo (0 : ℝ) 1 ×ˢ Cube' := by
      ext x
      rw [mem_preimage, ← himg, mem_preimage, e.apply_symm_apply]
    have hD_int : IntegrableOn D (Ioo (0 : ℝ) 1 ×ˢ Cube') := by
      have hint_sub : IntegrableOn (fun t => Φ (k + 1) t - Φ k t) Cube :=
        (hΦ_int (k + 1)).sub (hΦ_int k)
      rw [IntegrableOn, ← hpre]
      have mp_symm := mp.symm
      exact (mp_symm.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)
        (f := fun t => Φ (k + 1) t - Φ k t) (s := Cube)).mpr hint_sub
    have hD_prod : Integrable D ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Cube')) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hD_int
    have h_int_eq : ∫ t in Cube, (Φ (k + 1) t - Φ k t) =
        ∫ t' in Cube', ∫ s in Ioo (0 : ℝ) 1, D (s, t') := by
      have h1 : ∫ t in Cube, (Φ (k + 1) t - Φ k t) = ∫ x in Ioo (0 : ℝ) 1 ×ˢ Cube', D x := by
        rw [← hpre]
        have mp_symm := mp.symm
        exact (mp_symm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
          (fun t => Φ (k + 1) t - Φ k t) Cube).symm
      rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod_symm D hD_prod
    have h_inner_pos : ∀ t' ∈ Cube', 0 < ∫ s in Ioo (0 : ℝ) 1, D (s, t') := by
      intro t' ht'
      have hc0 : 0 < c t' := hc_pos t' ht'
      have h_eq_s : ∀ s, D (s, t') =
          (hDensity p₂ s ^ (1 / β) + c t') ^ β - (hDensity p₁ s ^ (1 / β) + c t') ^ β :=
        fun s => h_diff_eq s t'
      simp_rw [h_eq_s]
      have hint_s : ∀ q, 0 < q →
          IntegrableOn (fun s => (hDensity q s ^ (1 / β) + c t') ^ β) (Ioo 0 1) := by
        intro q hq
        have h_dom : ∀ s ∈ Ioo (0 : ℝ) 1,
            (hDensity q s ^ (1 / β) + c t') ^ β ≤ (2 : ℝ) ^ β * (hDensity q s + c t' ^ β) := by
          intro s hs
          have hq_nonneg : 0 ≤ hDensity q s ^ (1 / β) := Real.rpow_nonneg (hDensity_pos hq hs).le _
          have hmax : hDensity q s ^ (1 / β) + c t' ≤ 2 * max (hDensity q s ^ (1 / β)) (c t') := by
            linarith [le_max_left (hDensity q s ^ (1 / β)) (c t'),
              le_max_right (hDensity q s ^ (1 / β)) (c t')]
          have hpow : (hDensity q s ^ (1 / β) + c t') ^ β ≤
              (2 * max (hDensity q s ^ (1 / β)) (c t')) ^ β :=
            Real.rpow_le_rpow (add_nonneg hq_nonneg hc0.le) hmax (by linarith)
          rw [Real.mul_rpow (by norm_num) (le_max_of_le_right hc0.le)] at hpow
          refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rcases le_total (hDensity q s ^ (1 / β)) (c t') with hle | hge
          · rw [max_eq_right hle]
            linarith [hDensity_pos hq hs]
          · rw [max_eq_left hge, ← Real.rpow_mul (hDensity_pos hq hs).le,
              one_div_mul_cancel (by linarith : β ≠ 0), Real.rpow_one]
            linarith [Real.rpow_pos_of_pos hc0 β]
        have hfin : volume (Ioo (0 : ℝ) 1) < ⊤ := by simp
        refine (((integrableOn_hDensity hq).add
          (integrableOn_const (C := c t' ^ β) (hs := hfin.ne))).const_mul ((2 : ℝ) ^ β)).mono' ?_ ?_
        · refine Measurable.aestronglyMeasurable ?_
          unfold hDensity
          fun_prop
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg
            (Real.rpow_nonneg (hDensity_pos hq hs).le _) hc0.le) _)]
          exact h_dom s hs
      rw [integral_sub (hint_s p₂ hp₂) (hint_s p₁ hp₁)]
      exact sub_pos.mpr (one_dim_cut_lt hp₂ hp hβ hc0)
    have h_outer_int : IntegrableOn (fun t' => ∫ s in Ioo (0 : ℝ) 1, D (s, t')) Cube' :=
      hD_prod.integral_prod_right
    have h_outer_nonneg : ∀ᵐ t' ∂(volume.restrict Cube'), 0 ≤ ∫ s in Ioo (0 : ℝ) 1, D (s, t') := by
      filter_upwards [ae_restrict_mem hCube'_meas] with t' ht'
      exact (h_inner_pos t' ht').le
    have h_cube'_pos : 0 < volume (Function.support (fun t' => ∫ s in Ioo (0 : ℝ) 1, D (s, t')) ∩ Cube') := by
      have hsub : Cube' ⊆ Function.support (fun t' => ∫ s in Ioo (0 : ℝ) 1, D (s, t')) ∩ Cube' :=
        fun t' ht' => ⟨ne_of_gt (h_inner_pos t' ht'), ht'⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      have h_eq_pi : Cube' = Set.pi Set.univ (fun _ => Ioo (0 : ℝ) 1) := by
        ext t'; simp [Cube']
      rw [h_eq_pi, volume_pi, Measure.pi_pi]
      simp
    have hpos_outer : 0 < ∫ t' in Cube', ∫ s in Ioo (0 : ℝ) 1, D (s, t') :=
      (setIntegral_pos_iff_support_of_nonneg_ae h_outer_nonneg h_outer_int).mpr h_cube'_pos
    rw [← h_int_eq, integral_sub (hΦ_int (k + 1)) (hΦ_int k)] at hpos_outer
    linarith
  have h_chain : ∀ k ≤ m + 1, ∫ t in Cube, Φ 0 t ≤ ∫ t in Cube, Φ k t := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact le_trans (ih (by omega)) (h_step k hk).le
  have h_strict : ∫ t in Cube, Φ 0 t < ∫ t in Cube, Φ (m + 1) t :=
    lt_of_le_of_lt (h_chain m (by omega)) (h_step m (Nat.lt_succ_self m))
  have h0_eq : (fun t => Φ 0 t) = (fun t => (∑ i, hDensity p₁ (t i) ^ (1 / β)) ^ β) := by
    ext t; simp [Φ]
  have hm_eq : (fun t => Φ (m + 1) t) = (fun t => (∑ i, hDensity p₂ (t i) ^ (1 / β)) ^ β) := by
    ext t
    dsimp [Φ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  rw [h0_eq, hm_eq] at h_strict
  exact h_strict

end
