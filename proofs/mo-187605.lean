import OMAStatements.S_mo_187605

/-!
Proof of MathOverflow 187605 (`OMA.S_mo_187605.main`).
-/

namespace OMA.P_mo_187605

open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_187605

private lemma l2Sq_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (f : ℝ → ℝ) : 0 ≤ l2Sq ℓ f :=
  intervalIntegral.integral_nonneg hℓ fun _ _ => sq_nonneg _

private lemma l2Sq_eq_setIntegral {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (f : ℝ → ℝ) :
    l2Sq ℓ f = ∫ x in Set.Ioc 0 ℓ, (f x) ^ 2 :=
  intervalIntegral.integral_of_le hℓ

private lemma l2Sq_congr_ae {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] g) :
    l2Sq ℓ f = l2Sq ℓ g := by
  rw [l2Sq_eq_setIntegral hℓ, l2Sq_eq_setIntegral hℓ]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

private lemma memLp_to_intervalIntegrable {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ))) :
    IntervalIntegrable f volume 0 ℓ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ]
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 ℓ) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun x : ℝ => (f x) ^ 2) (Set.Ioc 0 ℓ) := hf.integrable_sq
  refine (h1.add h2).mono' hf.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith only [abs_nonneg (f x), sq_abs (f x)]

private lemma continuousOn_memLp {ℓ : ℝ} (_hℓ : 0 ≤ ℓ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 ℓ)) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
  have hint1 : IntegrableOn f (Set.Ioc 0 ℓ) := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun x => (f x) ^ 2) (Set.Ioc 0 ℓ) :=
    (hf.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  exact (memLp_two_iff_integrable_sq hint1.aestronglyMeasurable).mpr hint2

private lemma memLp_mul_of_le_one {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f c : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ)))
    (hc : ContinuousOn c (Set.Icc 0 ℓ)) (h1 : ∀ x, |c x| ≤ 1) :
    MemLp (fun x => f x * c x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
  hf.of_le_mul
    (hf.aestronglyMeasurable.mul
      (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg (f x)) (h1 x)).trans_eq (one_mul _).symm)

private lemma l2Sq_norm_toLp {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ))) :
    ‖hf.toLp f‖ ^ 2 = l2Sq ℓ f := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, l2Sq_eq_setIntegral hℓ]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

private lemma memLp_sub_deriv {ℓ : ℝ} (hℓ : 0 < ℓ) {f g : ℝ → ℝ}
    (hf : IsH1 ℓ f) (hg : IsH1 ℓ g) :
    deriv (f - g) =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] (fun x => deriv f x - deriv g x) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hf.1.ae_differentiableAt, hg.1.ae_differentiableAt] with x hfx hgx hx
  have hx' : x ∈ Set.uIcc 0 ℓ := by
    rw [Set.uIcc_of_le hℓ.le]
    exact Set.Ioc_subset_Icc_self hx
  exact deriv_sub (hfx hx') (hgx hx')

private lemma isH1_sub {ℓ : ℝ} (hℓ : 0 < ℓ) {f g : ℝ → ℝ} (hf : IsH1 ℓ f) (hg : IsH1 ℓ g) :
    IsH1 ℓ (f - g) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  exact (hf.2.sub hg.2).ae_eq (memLp_sub_deriv hℓ hf hg).symm

private lemma isH1_memLp {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f : ℝ → ℝ} (hf : IsH1 ℓ f) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
  refine continuousOn_memLp hℓ ?_
  rw [← Set.uIcc_of_le hℓ]
  exact hf.1.continuousOn

private lemma integral_sq_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf1 : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => (f x) ^ 2) volume a b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, (f x) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let m : ℝ := (∫ x in a..b, f x) / (b - a)
  have hnonneg : 0 ≤ ∫ x in a..b, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hcm : IntervalIntegrable (fun x => m * f x) volume a b := hf1.const_mul m
  have hc2 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume a b := intervalIntegrable_const
  have hexp : ∫ x in a..b, (f x - m) ^ 2 =
      (∫ x in a..b, (f x) ^ 2) - 2 * m * (∫ x in a..b, f x) + m ^ 2 * (b - a) := by
    have hfun : (fun x => (f x - m) ^ 2) =
        (fun x => (f x) ^ 2 - (2 * m) * f x + m ^ 2) := by
      ext x
      ring
    rw [hfun, intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * m))) hc2,
      intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (b - a) (m ^ 2)]
  rw [hexp] at hnonneg
  have hm_eq : m * (b - a) = ∫ x in a..b, f x := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hquad : (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, (f x) ^ 2 := by
    have hs : 0 ≤ ((∫ x in a..b, (f x) ^ 2) - 2 * m * (m * (b - a)) + m ^ 2 * (b - a)) * (b - a) :=
      mul_nonneg (by rwa [← hm_eq] at hnonneg) hba.le
    have hid : ((∫ x in a..b, (f x) ^ 2) - 2 * m * (m * (b - a)) + m ^ 2 * (b - a)) * (b - a) =
        (b - a) * (∫ x in a..b, (f x) ^ 2) - (m * (b - a)) ^ 2 := by ring
    rw [hid, hm_eq] at hs
    linarith
  exact hquad

private lemma poincare_pt {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ} (hf : IsH1 ℓ f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 ℓ) (hfx₀ : f x₀ = 0) :
    l2Sq ℓ f ≤ ℓ ^ 2 * l2Sq ℓ (deriv f) := by
  have hint1 : IntervalIntegrable (deriv f) volume 0 ℓ :=
    memLp_to_intervalIntegrable hℓ.le hf.2
  have hint2 : IntervalIntegrable (fun x => (deriv f x) ^ 2) volume 0 ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hf.2.integrable_sq
  have hbound : ∀ x ∈ Set.Icc 0 ℓ, (f x) ^ 2 ≤ ℓ * l2Sq ℓ (deriv f) := by
    intro x hx
    have hu : Set.uIcc x₀ x ⊆ Set.uIcc 0 ℓ := by
      rw [Set.uIcc_of_le hℓ.le]
      exact Set.uIcc_subset_Icc hx₀ hx
    have hf_sub : AbsolutelyContinuousOnInterval f x₀ x := hf.1.mono hu
    have hftc : f x = ∫ t in x₀..x, deriv f t := by
      rw [hf_sub.integral_deriv_eq_sub, hfx₀, sub_zero]
    have hcs1 : IntervalIntegrable (deriv f) volume (min x₀ x) (max x₀ x) := by
      refine hint1.mono_set ?_
      rw [Set.uIcc_of_le min_le_max, Set.uIcc_of_le hℓ.le]
      exact Set.Icc_subset_Icc (le_min hx₀.1 hx.1) (max_le hx₀.2 hx.2)
    have hcs2 : IntervalIntegrable (fun t => (deriv f t) ^ 2) volume (min x₀ x) (max x₀ x) := by
      refine hint2.mono_set ?_
      rw [Set.uIcc_of_le min_le_max, Set.uIcc_of_le hℓ.le]
      exact Set.Icc_subset_Icc (le_min hx₀.1 hx.1) (max_le hx₀.2 hx.2)
    have hsq : (∫ t in x₀..x, deriv f t) ^ 2 = (∫ t in (min x₀ x)..(max x₀ x), deriv f t) ^ 2 := by
      rcases le_total x₀ x with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, intervalIntegral.integral_symm, neg_sq]
    rw [hftc, hsq]
    have hcs := integral_sq_cauchy_schwarz min_le_max hcs1 hcs2
    have hlen : max x₀ x - min x₀ x ≤ ℓ := by
      have h1 : max x₀ x ≤ ℓ := max_le hx₀.2 hx.2
      have h2 : 0 ≤ min x₀ x := le_min hx₀.1 hx.1
      linarith
    have hint_le : ∫ t in (min x₀ x)..(max x₀ x), (deriv f t) ^ 2 ≤ l2Sq ℓ (deriv f) := by
      rw [l2Sq]
      refine intervalIntegral.integral_mono_interval (le_min hx₀.1 hx.1) min_le_max
        (max_le hx₀.2 hx.2) ?_ hint2
      exact Eventually.of_forall fun _ => sq_nonneg _
    have h0 : 0 ≤ ∫ t in (min x₀ x)..(max x₀ x), (deriv f t) ^ 2 :=
      intervalIntegral.integral_nonneg min_le_max fun _ _ => sq_nonneg _
    nlinarith [hℓ.le]
  have hfc : ContinuousOn f (Set.Icc 0 ℓ) := by
    rw [← Set.uIcc_of_le hℓ.le]
    exact hf.1.continuousOn
  have hint_f2 : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 ℓ :=
    ((hfc.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr)
  have hint_const : IntervalIntegrable (fun _ : ℝ => ℓ * l2Sq ℓ (deriv f)) volume 0 ℓ :=
    intervalIntegrable_const
  calc
    l2Sq ℓ f ≤ ∫ _ in (0)..ℓ, ℓ * l2Sq ℓ (deriv f) :=
      intervalIntegral.integral_mono_on hℓ.le hint_f2 hint_const hbound
    _ = ℓ ^ 2 * l2Sq ℓ (deriv f) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring

private lemma exists_zero_of_integral_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 ℓ)) (hint : ∫ x in (0)..ℓ, f x = 0) :
    ∃ x₀ ∈ Set.Icc 0 ℓ, f x₀ = 0 := by
  by_contra hnz
  push Not at hnz
  have hzero_mem : (0 : ℝ) ∈ Set.Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
  by_cases hneg : ∃ a ∈ Set.Icc 0 ℓ, f a < 0
  · by_cases hpos : ∃ b ∈ Set.Icc 0 ℓ, 0 < f b
    · rcases hneg with ⟨a, ha, hfa⟩
      rcases hpos with ⟨b, hb, hfb⟩
      have hsub : Set.uIcc a b ⊆ Set.Icc 0 ℓ := Set.uIcc_subset_Icc ha hb
      have hiv : (0 : ℝ) ∈ Set.uIcc (f a) (f b) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨hfa.le, hfb.le⟩
      obtain ⟨x₀, hx₀, hfx₀⟩ := intermediate_value_uIcc (hf.mono hsub) hiv
      exact hnz x₀ (hsub hx₀) hfx₀
    · push Not at hpos
      rcases hneg with ⟨a, ha, hfa⟩
      have hgt : 0 < ∫ x in (0)..ℓ, (-f x) := by
        refine intervalIntegral.integral_pos hℓ hf.neg ?_ ⟨a, ha, neg_pos.mpr hfa⟩
        intro x hx
        exact neg_nonneg.mpr (hpos x (Set.Ioc_subset_Icc_self hx))
      rw [intervalIntegral.integral_neg, hint, neg_zero] at hgt
      exact lt_irrefl 0 hgt
  · push Not at hneg
    have hpos0 : 0 < f 0 := lt_of_le_of_ne (hneg 0 hzero_mem) (hnz 0 hzero_mem).symm
    have hgt : 0 < ∫ x in (0)..ℓ, f x :=
      intervalIntegral.integral_pos hℓ hf (fun x hx => hneg x (Set.Ioc_subset_Icc_self hx))
        ⟨0, hzero_mem, hpos0⟩
    linarith

private lemma poincare_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ} (hf : IsH1 ℓ f) (hf0 : f 0 = 0) :
    l2Sq ℓ f ≤ ℓ ^ 2 * l2Sq ℓ (deriv f) :=
  poincare_pt hℓ hf ⟨le_rfl, hℓ.le⟩ hf0

private lemma poincare_mean_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ} (hf : IsH1 ℓ f)
    (hmean : ∫ x in (0)..ℓ, f x = 0) :
    l2Sq ℓ f ≤ ℓ ^ 2 * l2Sq ℓ (deriv f) := by
  have hfc : ContinuousOn f (Set.Icc 0 ℓ) := by
    rw [← Set.uIcc_of_le hℓ.le]
    exact hf.1.continuousOn
  obtain ⟨x₀, hx₀, hfx₀⟩ := exists_zero_of_integral_zero hℓ hfc hmean
  exact poincare_pt hℓ hf hx₀ hfx₀

private lemma l2Sq_add_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 ℓ))) :
    l2Sq ℓ (fun x => f x + g x) ≤ 2 * l2Sq ℓ f + 2 * l2Sq ℓ g := by
  have h1 : IntervalIntegrable (fun x => (f x + g x) ^ 2) volume 0 ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ).mpr (hf.add hg).integrable_sq
  have h2 : IntervalIntegrable (fun x => 2 * (f x) ^ 2 + 2 * (g x) ^ 2) volume 0 ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ).mpr
      ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2))
  have hle : l2Sq ℓ (fun x => f x + g x) ≤ ∫ x in (0)..ℓ, (2 * (f x) ^ 2 + 2 * (g x) ^ 2) :=
    intervalIntegral.integral_mono_on hℓ h1 h2 fun x _ => by nlinarith [sq_nonneg (f x - g x)]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ).mpr (hf.integrable_sq.const_mul 2))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ).mpr (hg.integrable_sq.const_mul 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  exact hle

private lemma l2Sq_sub_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 ℓ))) :
    l2Sq ℓ (fun x => f x - g x) ≤ 2 * l2Sq ℓ f + 2 * l2Sq ℓ g := by
  have heq : (fun x => f x - g x) = (fun x => f x + (-g) x) := by
    ext x; dsimp only [Pi.neg_apply]; ring
  rw [heq]
  calc
    l2Sq ℓ (fun x => f x + (-g) x) ≤ 2 * l2Sq ℓ f + 2 * l2Sq ℓ (-g) :=
      l2Sq_add_le hℓ hf hg.neg
    _ = 2 * l2Sq ℓ f + 2 * l2Sq ℓ g := by
      congr 2
      simp only [l2Sq, Pi.neg_apply, neg_sq]

private lemma l2Sq_const_mul {ℓ c : ℝ} (_hℓ : 0 ≤ ℓ) (f : ℝ → ℝ) :
    l2Sq ℓ (fun x => c * f x) = c ^ 2 * l2Sq ℓ f := by
  simp only [l2Sq, mul_pow, intervalIntegral.integral_const_mul]

private lemma upper_bound {ℓ A B C l : ℝ} (hℓ : 0 < ℓ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (φ ψ w : ℝ → ℝ) (hφ : IsH01 ℓ φ) (hψ : IsHStar1 ℓ ψ) (hw : IsHStar1 ℓ w) :
    norm1Sq A B C l ℓ φ ψ w ≤
      (4 * A * (1 + ℓ ^ 2 * (1 + l ^ 2)) + 2 * B * (1 + l ^ 2 * ℓ ^ 2) + C) *
        norm2Sq ℓ φ ψ w := by
  have hφ_m : MemLp φ 2 (volume.restrict (Set.Ioc 0 ℓ)) := isH1_memLp hℓ.le hφ.1
  have hψ_m : MemLp ψ 2 (volume.restrict (Set.Ioc 0 ℓ)) := isH1_memLp hℓ.le hψ.1
  have hw_m : MemLp w 2 (volume.restrict (Set.Ioc 0 ℓ)) := isH1_memLp hℓ.le hw.1
  have hPφ : l2Sq ℓ φ ≤ ℓ ^ 2 * l2Sq ℓ (deriv φ) := poincare_zero hℓ hφ.1 hφ.2.1
  have hPψ : l2Sq ℓ ψ ≤ ℓ ^ 2 * l2Sq ℓ (deriv ψ) := poincare_mean_zero hℓ hψ.1 hψ.2
  have hPw : l2Sq ℓ w ≤ ℓ ^ 2 * l2Sq ℓ (deriv w) := poincare_mean_zero hℓ hw.1 hw.2
  have h1 : l2Sq ℓ (fun x => deriv φ x + ψ x + l * w x) ≤
      4 * l2Sq ℓ (deriv φ) + 4 * l2Sq ℓ ψ + 2 * l ^ 2 * l2Sq ℓ w := by
    have hstep1 := l2Sq_add_le hℓ.le (hφ.1.2.add hψ_m) (hw_m.const_mul l)
    have hstep2 := l2Sq_add_le hℓ.le hφ.1.2 hψ_m
    rw [l2Sq_const_mul hℓ.le] at hstep1
    change l2Sq ℓ (fun x => deriv φ x + ψ x + l * w x) ≤
      2 * l2Sq ℓ (fun x => deriv φ x + ψ x) + 2 * (l ^ 2 * l2Sq ℓ w) at hstep1
    rw [← mul_assoc] at hstep1
    linarith only [hstep1, hstep2]
  have h2 : l2Sq ℓ (fun x => deriv w x - l * φ x) ≤
      2 * l2Sq ℓ (deriv w) + 2 * l ^ 2 * l2Sq ℓ φ := by
    have hstep := l2Sq_sub_le hℓ.le hw.1.2 (hφ_m.const_mul l)
    rw [l2Sq_const_mul hℓ.le, ← mul_assoc] at hstep
    exact hstep
  have hφ'0 := l2Sq_nonneg hℓ.le (deriv φ)
  have hw'0 := l2Sq_nonneg hℓ.le (deriv w)
  have hψ'0 := l2Sq_nonneg hℓ.le (deriv ψ)
  have hl_sq : 0 ≤ l ^ 2 := sq_nonneg l
  have hℓ_sq : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hterm1 : A * l2Sq ℓ (fun x => deriv φ x + ψ x + l * w x) ≤
      A * (4 * l2Sq ℓ (deriv φ) + 4 * ℓ ^ 2 * l2Sq ℓ (deriv ψ) +
        2 * l ^ 2 * ℓ ^ 2 * l2Sq ℓ (deriv w)) := by
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    have hPw' := mul_le_mul_of_nonneg_left hPw (by positivity : 0 ≤ 2 * l ^ 2)
    have hPψ' := mul_le_mul_of_nonneg_left hPψ (by positivity : (0 : ℝ) ≤ 4)
    linarith only [h1, hPw', hPψ']
  have hterm2 : B * l2Sq ℓ (fun x => deriv w x - l * φ x) ≤
      B * (2 * l2Sq ℓ (deriv w) + 2 * l ^ 2 * ℓ ^ 2 * l2Sq ℓ (deriv φ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    have hPφ' := mul_le_mul_of_nonneg_left hPφ (by positivity : 0 ≤ 2 * l ^ 2)
    linarith only [h2, hPφ']
  have hc1 : 4 * A + 2 * B * l ^ 2 * ℓ ^ 2 ≤
      4 * A * (1 + ℓ ^ 2 * (1 + l ^ 2)) + 2 * B * (1 + l ^ 2 * ℓ ^ 2) + C := by
    have : 0 ≤ 4 * A * ℓ ^ 2 * (1 + l ^ 2) + 2 * B + C := by positivity
    linarith only [this]
  have hc2 : 4 * A * ℓ ^ 2 + C ≤
      4 * A * (1 + ℓ ^ 2 * (1 + l ^ 2)) + 2 * B * (1 + l ^ 2 * ℓ ^ 2) + C := by
    have : 0 ≤ 4 * A * (1 + ℓ ^ 2 * l ^ 2) + 2 * B * (1 + l ^ 2 * ℓ ^ 2) := by positivity
    linarith only [this]
  have hc3 : 2 * A * l ^ 2 * ℓ ^ 2 + 2 * B ≤
      4 * A * (1 + ℓ ^ 2 * (1 + l ^ 2)) + 2 * B * (1 + l ^ 2 * ℓ ^ 2) + C := by
    have : 0 ≤ 4 * A * (1 + ℓ ^ 2) + 2 * A * l ^ 2 * ℓ ^ 2 + 2 * B * l ^ 2 * ℓ ^ 2 + C := by
      positivity
    linarith only [this]
  have hm1 := mul_le_mul_of_nonneg_right hc1 hφ'0
  have hm2 := mul_le_mul_of_nonneg_right hc2 hψ'0
  have hm3 := mul_le_mul_of_nonneg_right hc3 hw'0
  rw [norm1Sq, norm2Sq]
  linarith only [hterm1, hterm2, hm1, hm2, hm3]

private lemma sin_mul_ne_zero {ℓ l : ℝ} (hℓ : 0 < ℓ) (hl : 0 < l)
    (hne : ∀ n : ℕ, l ≠ (n : ℝ) * Real.pi / ℓ) : Real.sin (l * ℓ) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra hk0
    push Not at hk0
    have hk_le : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    have hprod : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk_le Real.pi_pos.le
    nlinarith [mul_pos hl hℓ]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hkpos.le
  apply hne n
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  rw [Int.cast_natCast] at hk
  field_simp [hℓ0]
  linarith only [hk]

private lemma cos_sin_ac {ℓ l : ℝ} (_hℓ : 0 ≤ ℓ) :
    AbsolutelyContinuousOnInterval (fun x => Real.cos (l * x)) 0 ℓ ∧
      AbsolutelyContinuousOnInterval (fun x => Real.sin (l * x)) 0 ℓ := by
  have hc1 : ContDiff ℝ 1 (fun x : ℝ => Real.cos (l * x)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs1 : ContDiff ℝ 1 (fun x : ℝ => Real.sin (l * x)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  exact ⟨hc1.contDiffOn.absolutelyContinuousOnInterval, hs1.contDiffOn.absolutelyContinuousOnInterval⟩

private lemma lower_bound {ℓ A B C l : ℝ} (hℓ : 0 < ℓ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hl : 0 < l) (hsin : Real.sin (l * ℓ) ≠ 0)
    (φ ψ w : ℝ → ℝ) (hφ : IsH01 ℓ φ) (hψ : IsHStar1 ℓ ψ) (hw : IsHStar1 ℓ w) :
    norm2Sq ℓ φ ψ w ≤
      ((16 * (1 + l ^ 2) * (1 + (2 * ℓ) ^ 2 + 2 * ℓ ^ 2 * (1 / |Real.sin (l * ℓ)| + 1) ^ 2)) *
        ((1 / A) + (1 / B) + (1 + ℓ ^ 2) / C) + 3 / C) *
        norm1Sq A B C l ℓ φ ψ w := by
  let f : ℝ → ℝ := fun x => deriv φ x + ψ x + l * w x
  let g : ℝ → ℝ := fun x => deriv w x - l * φ x
  let h : ℝ → ℝ := deriv ψ
  let cosl : ℝ → ℝ := fun x => Real.cos (l * x)
  let sinl : ℝ → ℝ := fun x => Real.sin (l * x)
  let P : ℝ → ℝ := fun x => φ x * cosl x + w x * sinl x
  let Q : ℝ → ℝ := fun x => -φ x * sinl x + w x * cosl x
  have hcos_c : ContinuousOn cosl (Set.Icc 0 ℓ) := by fun_prop
  have hsin_c : ContinuousOn sinl (Set.Icc 0 ℓ) := by fun_prop
  have hcs := cos_sin_ac (l := l) hℓ.le
  have hP_ac : AbsolutelyContinuousOnInterval P 0 ℓ :=
    (hφ.1.1.mul hcs.1).add (hw.1.1.mul hcs.2)
  have hQ_ac : AbsolutelyContinuousOnInterval Q 0 ℓ :=
    ((hφ.1.1.neg).mul hcs.2).add (hw.1.1.mul hcs.1)
  have hP_ae : deriv P =ᵐ[volume.restrict (Set.Ioc 0 ℓ)]
      (fun x => (f x - ψ x) * cosl x + g x * sinl x) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hφ.1.1.ae_differentiableAt, hw.1.1.ae_differentiableAt] with x hφx hwx hx
    have hx' : x ∈ Set.uIcc 0 ℓ := by
      rw [Set.uIcc_of_le hℓ.le]
      exact Set.Ioc_subset_Icc_self hx
    have hdφ := (hφx hx').hasDerivAt
    have hdw := (hwx hx').hasDerivAt
    have hdc : HasDerivAt cosl (-l * sinl x) x := by
      refine ((Real.hasDerivAt_cos (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [sinl]; ring
    have hds : HasDerivAt sinl (l * cosl x) x := by
      refine ((Real.hasDerivAt_sin (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [cosl]; ring
    have hdP : HasDerivAt P ((f x - ψ x) * cosl x + g x * sinl x) x := by
      refine ((hdφ.mul hdc).add (hdw.mul hds)).congr_deriv ?_
      dsimp only [f, g]
      ring
    exact hdP.deriv
  have hQ_ae : deriv Q =ᵐ[volume.restrict (Set.Ioc 0 ℓ)]
      (fun x => -(f x - ψ x) * sinl x + g x * cosl x) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hφ.1.1.ae_differentiableAt, hw.1.1.ae_differentiableAt] with x hφx hwx hx
    have hx' : x ∈ Set.uIcc 0 ℓ := by
      rw [Set.uIcc_of_le hℓ.le]
      exact Set.Ioc_subset_Icc_self hx
    have hdφ := (hφx hx').hasDerivAt
    have hdw := (hwx hx').hasDerivAt
    have hdc : HasDerivAt cosl (-l * sinl x) x := by
      refine ((Real.hasDerivAt_cos (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [sinl]; ring
    have hds : HasDerivAt sinl (l * cosl x) x := by
      refine ((Real.hasDerivAt_sin (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [cosl]; ring
    have hdQ : HasDerivAt Q (-(f x - ψ x) * sinl x + g x * cosl x) x := by
      refine ((hdφ.neg.mul hds).add (hdw.mul hdc)).congr_deriv ?_
      dsimp only [f, g, Pi.neg_apply]
      ring
    exact hdQ.deriv
  have hφ_m := isH1_memLp hℓ.le hφ.1
  have hψ_m := isH1_memLp hℓ.le hψ.1
  have hw_m := isH1_memLp hℓ.le hw.1
  have hf_m : MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ)) := (hφ.1.2.add hψ_m).add (hw_m.const_mul l)
  have hg_m : MemLp g 2 (volume.restrict (Set.Ioc 0 ℓ)) := hw.1.2.sub (hφ_m.const_mul l)
  let Nfgψ := l2Sq ℓ f + l2Sq ℓ g + l2Sq ℓ ψ
  have hP'_sq : l2Sq ℓ (deriv P) ≤ 4 * Nfgψ := by
    rw [l2Sq_congr_ae hℓ.le hP_ae]
    have hm1 : MemLp (fun x => (f x - ψ x) * cosl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hf_m.sub hψ_m) hcos_c (fun x => Real.abs_cos_le_one (l * x))
    have hm2 : MemLp (fun x => g x * sinl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hg_m) hsin_c (fun x => Real.abs_sin_le_one (l * x))
    have hstep := l2Sq_add_le hℓ.le hm1 hm2
    have hsub := l2Sq_sub_le hℓ.le hf_m hψ_m
    have hm1_le : l2Sq ℓ (fun x => (f x - ψ x) * cosl x) ≤ l2Sq ℓ (fun x => f x - ψ x) := by
      refine intervalIntegral.integral_mono_on hℓ.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hm1.integrable_sq)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr (hf_m.sub hψ_m).integrable_sq)
        fun x _ => ?_
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
    have hm2_le : l2Sq ℓ (fun x => g x * sinl x) ≤ l2Sq ℓ g := by
      refine intervalIntegral.integral_mono_on hℓ.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hm2.integrable_sq)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hg_m.integrable_sq)
        fun x _ => ?_
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)
    have hg0 := l2Sq_nonneg hℓ.le g
    have hf0 := l2Sq_nonneg hℓ.le f
    have hψ0 := l2Sq_nonneg hℓ.le ψ
    dsimp only [Nfgψ]
    linarith only [hstep, hsub, hm1_le, hm2_le, hg0, hf0, hψ0]
  have hQ'_sq : l2Sq ℓ (deriv Q) ≤ 4 * Nfgψ := by
    rw [l2Sq_congr_ae hℓ.le hQ_ae]
    have hm1 : MemLp (fun x => -(f x - ψ x) * sinl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le ((hf_m.sub hψ_m).neg) hsin_c (fun x => Real.abs_sin_le_one (l * x))
    have hm2 : MemLp (fun x => g x * cosl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hg_m) hcos_c (fun x => Real.abs_cos_le_one (l * x))
    have hstep := l2Sq_add_le hℓ.le hm1 hm2
    have hsub := l2Sq_sub_le hℓ.le hf_m hψ_m
    have hm1_le : l2Sq ℓ (fun x => -(f x - ψ x) * sinl x) ≤ l2Sq ℓ (fun x => f x - ψ x) := by
      refine intervalIntegral.integral_mono_on hℓ.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hm1.integrable_sq)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr (hf_m.sub hψ_m).integrable_sq)
        fun x _ => ?_
      rw [mul_pow, neg_sq]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)
    have hm2_le : l2Sq ℓ (fun x => g x * cosl x) ≤ l2Sq ℓ g := by
      refine intervalIntegral.integral_mono_on hℓ.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hm2.integrable_sq)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hg_m.integrable_sq)
        fun x _ => ?_
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
    have hg0 := l2Sq_nonneg hℓ.le g
    have hf0 := l2Sq_nonneg hℓ.le f
    have hψ0 := l2Sq_nonneg hℓ.le ψ
    dsimp only [Nfgψ]
    linarith
  have hP0 : P 0 = 0 := by simp [P, cosl, sinl, hφ.2.1]
  have hP_memLp : MemLp (deriv P) 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
    have hcos_c : ContinuousOn cosl (Set.Icc 0 ℓ) := by fun_prop
    have hsin_c : ContinuousOn sinl (Set.Icc 0 ℓ) := by fun_prop
    have h1 : MemLp (fun x => (f x - ψ x) * cosl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hf_m.sub hψ_m) hcos_c (fun x => Real.abs_cos_le_one (l * x))
    have h2 : MemLp (fun x => g x * sinl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hg_m) hsin_c (fun x => Real.abs_sin_le_one (l * x))
    exact (h1.add h2).ae_eq hP_ae.symm
  have hQ_memLp : MemLp (deriv Q) 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
    have hcos_c : ContinuousOn cosl (Set.Icc 0 ℓ) := by fun_prop
    have hsin_c : ContinuousOn sinl (Set.Icc 0 ℓ) := by fun_prop
    have h1 : MemLp (fun x => -(f x - ψ x) * sinl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le ((hf_m.sub hψ_m).neg) hsin_c (fun x => Real.abs_sin_le_one (l * x))
    have h2 : MemLp (fun x => g x * cosl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hg_m) hcos_c (fun x => Real.abs_cos_le_one (l * x))
    exact (h1.add h2).ae_eq hQ_ae.symm
  have hP_bd : l2Sq ℓ P ≤ ℓ ^ 2 * l2Sq ℓ (deriv P) := poincare_zero hℓ ⟨hP_ac, hP_memLp⟩ hP0
  have hQℓ_eq : Q ℓ * sinl ℓ = P ℓ * cosl ℓ := by
    have hφℓ : φ ℓ = P ℓ * cosl ℓ - Q ℓ * sinl ℓ := by
      dsimp only [P, Q, cosl, sinl]
      have hsc := Real.sin_sq_add_cos_sq (l * ℓ)
      calc
        φ ℓ = φ ℓ * (Real.sin (l * ℓ) ^ 2 + Real.cos (l * ℓ) ^ 2) := by rw [hsc, mul_one]
        _ = (φ ℓ * Real.cos (l * ℓ) + w ℓ * Real.sin (l * ℓ)) * Real.cos (l * ℓ) -
            (-φ ℓ * Real.sin (l * ℓ) + w ℓ * Real.cos (l * ℓ)) * Real.sin (l * ℓ) := by ring
    rw [hφ.2.2] at hφℓ
    linarith only [hφℓ]
  have hPℓ_sq : (P ℓ) ^ 2 ≤ ℓ * l2Sq ℓ (deriv P) := by
    rw [show P ℓ = ∫ t in (0)..ℓ, deriv P t by rw [hP_ac.integral_deriv_eq_sub, hP0, sub_zero]]
    have hintP1 := memLp_to_intervalIntegrable hℓ.le hP_memLp
    have hintP2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hP_memLp.integrable_sq
    simpa [sub_zero, l2Sq] using integral_sq_cauchy_schwarz hℓ.le hintP1 hintP2
  have hQℓ_sq : (Q ℓ) ^ 2 ≤ (1 / |sinl ℓ|) ^ 2 * (ℓ * l2Sq ℓ (deriv P)) := by
    have hq : Q ℓ = P ℓ * cosl ℓ / sinl ℓ := eq_div_of_mul_eq hsin hQℓ_eq
    rw [hq, div_pow, mul_pow]
    have hcos1 : (cosl ℓ) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hsin2 : 0 < (sinl ℓ) ^ 2 := sq_pos_of_ne_zero hsin
    have hnum : P ℓ ^ 2 * cosl ℓ ^ 2 ≤ ℓ * l2Sq ℓ (deriv P) :=
      (mul_le_of_le_one_right (sq_nonneg _) hcos1).trans hPℓ_sq
    calc
      P ℓ ^ 2 * cosl ℓ ^ 2 / sinl ℓ ^ 2 ≤ ℓ * l2Sq ℓ (deriv P) / sinl ℓ ^ 2 :=
        div_le_div_of_nonneg_right hnum hsin2.le
      _ = (1 / |sinl ℓ|) ^ 2 * (ℓ * l2Sq ℓ (deriv P)) := by
        rw [one_div, inv_pow, sq_abs, div_eq_inv_mul]
  have hQ_bd : l2Sq ℓ Q ≤ 2 * ℓ * ((Q ℓ) ^ 2 + ℓ * l2Sq ℓ (deriv Q)) := by
    have hintQ1 := memLp_to_intervalIntegrable hℓ.le hQ_memLp
    have hintQ2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hQ_memLp.integrable_sq
    have hpt : ∀ x ∈ Set.Icc 0 ℓ, (Q x) ^ 2 ≤ 2 * ((Q ℓ) ^ 2 + ℓ * l2Sq ℓ (deriv Q)) := by
      intro x hx
      have hqftc : Q x = Q ℓ - ∫ t in x..ℓ, deriv Q t := by
        have hsub : AbsolutelyContinuousOnInterval Q x ℓ := hQ_ac.mono (by
          rw [Set.uIcc_of_le hℓ.le]
          exact Set.uIcc_subset_Icc hx ⟨hℓ.le, le_rfl⟩)
        linarith only [hsub.integral_deriv_eq_sub]
      have hcs1 : IntervalIntegrable (deriv Q) volume x ℓ := by
        refine hintQ1.mono_set ?_
        rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le hℓ.le]
        exact Set.Icc_subset_Icc hx.1 le_rfl
      have hcs2 : IntervalIntegrable (fun t => (deriv Q t) ^ 2) volume x ℓ := by
        refine hintQ2.mono_set ?_
        rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le hℓ.le]
        exact Set.Icc_subset_Icc hx.1 le_rfl
      have hcs := integral_sq_cauchy_schwarz hx.2 hcs1 hcs2
      have hint_le : ∫ t in x..ℓ, (deriv Q t) ^ 2 ≤ l2Sq ℓ (deriv Q) := by
        rw [l2Sq]
        refine intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl ?_ hintQ2
        exact Eventually.of_forall fun _ => sq_nonneg _
      have h0 : 0 ≤ ∫ t in x..ℓ, (deriv Q t) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ => sq_nonneg _
      have hlen : ℓ - x ≤ ℓ := by linarith only [hx.1]
      have hqsq : (∫ t in x..ℓ, deriv Q t) ^ 2 ≤ ℓ * l2Sq ℓ (deriv Q) := by
        calc
          (∫ t in x..ℓ, deriv Q t) ^ 2 ≤ (ℓ - x) * ∫ t in x..ℓ, (deriv Q t) ^ 2 := hcs
          _ ≤ ℓ * ∫ t in x..ℓ, (deriv Q t) ^ 2 := mul_le_mul_of_nonneg_right hlen h0
          _ ≤ ℓ * l2Sq ℓ (deriv Q) := mul_le_mul_of_nonneg_left hint_le hℓ.le
      rw [hqftc]
      nlinarith only [hqsq, sq_nonneg (Q ℓ + ∫ t in x..ℓ, deriv Q t)]
    have hQc : ContinuousOn Q (Set.Icc 0 ℓ) := by
      rw [← Set.uIcc_of_le hℓ.le]
      exact hQ_ac.continuousOn
    have hint_Q2 : IntervalIntegrable (fun x => (Q x) ^ 2) volume 0 ℓ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr
        ((hQc.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    calc
      l2Sq ℓ Q ≤ ∫ _ in (0)..ℓ, 2 * ((Q ℓ) ^ 2 + ℓ * l2Sq ℓ (deriv Q)) :=
        intervalIntegral.integral_mono_on hℓ.le hint_Q2 intervalIntegrable_const hpt
      _ = 2 * ℓ * ((Q ℓ) ^ 2 + ℓ * l2Sq ℓ (deriv Q)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
  have hφw_eq : ∀ x, (φ x) ^ 2 + (w x) ^ 2 = (P x) ^ 2 + (Q x) ^ 2 := by
    intro x
    dsimp only [P, Q, cosl, sinl]
    have hsc := Real.sin_sq_add_cos_sq (l * x)
    calc
      (φ x) ^ 2 + (w x) ^ 2 =
          ((φ x) ^ 2 + (w x) ^ 2) * (Real.sin (l * x) ^ 2 + Real.cos (l * x) ^ 2) := by
        rw [hsc, mul_one]
      _ = (φ x * Real.cos (l * x) + w x * Real.sin (l * x)) ^ 2 +
          (-φ x * Real.sin (l * x) + w x * Real.cos (l * x)) ^ 2 := by ring
  have hφw_sum : l2Sq ℓ φ + l2Sq ℓ w = l2Sq ℓ P + l2Sq ℓ Q := by
    have hφc := hφ_m.integrable_sq
    have hwc := hw_m.integrable_sq
    have hPc := (continuousOn_memLp hℓ.le (by rw [← Set.uIcc_of_le hℓ.le]; exact hP_ac.continuousOn)).integrable_sq
    have hQc := (continuousOn_memLp hℓ.le (by rw [← Set.uIcc_of_le hℓ.le]; exact hQ_ac.continuousOn)).integrable_sq
    rw [l2Sq, l2Sq, l2Sq, l2Sq,
      ← intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hφc)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hwc),
      ← intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hPc)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr hQc)]
    refine intervalIntegral.integral_congr fun x _ => hφw_eq x
  have hφw_N : l2Sq ℓ φ + l2Sq ℓ w ≤
      (4 * ℓ ^ 2 + 8 * ℓ ^ 2 * (1 / |sinl ℓ|) ^ 2 + 8 * ℓ ^ 2) * Nfgψ := by
    have hP_bd' : l2Sq ℓ P ≤ 4 * ℓ ^ 2 * Nfgψ := by
      calc
        l2Sq ℓ P ≤ ℓ ^ 2 * l2Sq ℓ (deriv P) := hP_bd
        _ ≤ ℓ ^ 2 * (4 * Nfgψ) := mul_le_mul_of_nonneg_left hP'_sq (sq_nonneg ℓ)
        _ = 4 * ℓ ^ 2 * Nfgψ := by ring
    have hQℓ_sq' : (Q ℓ) ^ 2 ≤ 4 * ℓ * (1 / |sinl ℓ|) ^ 2 * Nfgψ := by
      calc
        (Q ℓ) ^ 2 ≤ (1 / |sinl ℓ|) ^ 2 * (ℓ * l2Sq ℓ (deriv P)) := hQℓ_sq
        _ ≤ (1 / |sinl ℓ|) ^ 2 * (ℓ * (4 * Nfgψ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP'_sq hℓ.le) (sq_nonneg _)
        _ = 4 * ℓ * (1 / |sinl ℓ|) ^ 2 * Nfgψ := by ring
    have hQ_bd' : l2Sq ℓ Q ≤ (8 * ℓ ^ 2 * (1 / |sinl ℓ|) ^ 2 + 8 * ℓ ^ 2) * Nfgψ := by
      have hQ'_mul := mul_le_mul_of_nonneg_left hQ'_sq hℓ.le
      have hsum : (Q ℓ) ^ 2 + ℓ * l2Sq ℓ (deriv Q) ≤
          4 * ℓ * (1 / |sinl ℓ|) ^ 2 * Nfgψ + ℓ * (4 * Nfgψ) :=
        add_le_add hQℓ_sq' hQ'_mul
      have houter := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * ℓ)
      calc
        l2Sq ℓ Q ≤ 2 * ℓ * ((Q ℓ) ^ 2 + ℓ * l2Sq ℓ (deriv Q)) := hQ_bd
        _ ≤ 2 * ℓ * (4 * ℓ * (1 / |sinl ℓ|) ^ 2 * Nfgψ + ℓ * (4 * Nfgψ)) := houter
        _ = (8 * ℓ ^ 2 * (1 / |sinl ℓ|) ^ 2 + 8 * ℓ ^ 2) * Nfgψ := by ring
    linarith only [hφw_sum, hP_bd', hQ_bd']
  have hφ'_eq : deriv φ = (fun x => f x - ψ x - l * w x) := by
    ext x; dsimp only [f]; ring
  have hw'_eq : deriv w = (fun x => g x + l * φ x) := by
    ext x; dsimp only [g]; ring
  have hφ'_bd : l2Sq ℓ (deriv φ) ≤ 4 * l2Sq ℓ f + 4 * l2Sq ℓ ψ + 2 * l ^ 2 * l2Sq ℓ w := by
    rw [hφ'_eq]
    have h1 := l2Sq_sub_le hℓ.le (hf_m.sub hψ_m) (hw_m.const_mul l)
    have h2 := l2Sq_sub_le hℓ.le hf_m hψ_m
    rw [l2Sq_const_mul hℓ.le] at h1
    change l2Sq ℓ (fun x => f x - ψ x - l * w x) ≤
      2 * l2Sq ℓ (fun x => f x - ψ x) + 2 * (l ^ 2 * l2Sq ℓ w) at h1
    rw [← mul_assoc] at h1
    linarith only [h1, h2]
  have hw'_bd : l2Sq ℓ (deriv w) ≤ 2 * l2Sq ℓ g + 2 * l ^ 2 * l2Sq ℓ φ := by
    rw [hw'_eq]
    have h1 := l2Sq_add_le hℓ.le hg_m (hφ_m.const_mul l)
    rw [l2Sq_const_mul hℓ.le, ← mul_assoc] at h1
    exact h1
  have hPψ : l2Sq ℓ ψ ≤ ℓ ^ 2 * l2Sq ℓ (deriv ψ) := poincare_mean_zero hℓ hψ.1 hψ.2
  have hf_pos := l2Sq_nonneg hℓ.le f
  have hg_pos := l2Sq_nonneg hℓ.le g
  have hh_pos := l2Sq_nonneg hℓ.le (deriv ψ)
  have h1 : A * l2Sq ℓ f ≤ norm1Sq A B C l ℓ φ ψ w := by
    rw [norm1Sq]; dsimp only [f]
    have hb : 0 ≤ B * l2Sq ℓ (fun x => deriv w x - l * φ x) := mul_nonneg hB.le hg_pos
    have hc : 0 ≤ C * l2Sq ℓ (deriv ψ) := mul_nonneg hC.le hh_pos
    linarith only [hb, hc]
  have h2 : B * l2Sq ℓ g ≤ norm1Sq A B C l ℓ φ ψ w := by
    rw [norm1Sq]; dsimp only [g]
    have ha : 0 ≤ A * l2Sq ℓ (fun x => deriv φ x + ψ x + l * w x) := mul_nonneg hA.le hf_pos
    have hc : 0 ≤ C * l2Sq ℓ (deriv ψ) := mul_nonneg hC.le hh_pos
    linarith only [ha, hc]
  have h3 : C * l2Sq ℓ (deriv ψ) ≤ norm1Sq A B C l ℓ φ ψ w := by
    rw [norm1Sq]
    have ha : 0 ≤ A * l2Sq ℓ (fun x => deriv φ x + ψ x + l * w x) := mul_nonneg hA.le hf_pos
    have hb : 0 ≤ B * l2Sq ℓ (fun x => deriv w x - l * φ x) := mul_nonneg hB.le hg_pos
    linarith only [ha, hb]
  have hN1 : Nfgψ ≤ ((1 / A) + (1 / B) + (1 + ℓ ^ 2) / C) * norm1Sq A B C l ℓ φ ψ w := by
    have hf_le : l2Sq ℓ f ≤ (1 / A) * norm1Sq A B C l ℓ φ ψ w := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / A)
      rwa [← mul_assoc, one_div_mul_cancel hA.ne', one_mul] at this
    have hg_le : l2Sq ℓ g ≤ (1 / B) * norm1Sq A B C l ℓ φ ψ w := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / B)
      rwa [← mul_assoc, one_div_mul_cancel hB.ne', one_mul] at this
    have hh_le : l2Sq ℓ (deriv ψ) ≤ (1 / C) * norm1Sq A B C l ℓ φ ψ w := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / C)
      rwa [← mul_assoc, one_div_mul_cancel hC.ne', one_mul] at this
    have hψ_le : l2Sq ℓ ψ ≤ (ℓ ^ 2 / C) * norm1Sq A B C l ℓ φ ψ w := by
      calc
        l2Sq ℓ ψ ≤ ℓ ^ 2 * l2Sq ℓ (deriv ψ) := hPψ
        _ ≤ ℓ ^ 2 * ((1 / C) * norm1Sq A B C l ℓ φ ψ w) :=
          mul_le_mul_of_nonneg_left hh_le (sq_nonneg ℓ)
        _ = (ℓ ^ 2 / C) * norm1Sq A B C l ℓ φ ψ w := by ring
    dsimp only [Nfgψ]
    have hadd := add_le_add (add_le_add hf_le hg_le) hψ_le
    calc
      l2Sq ℓ f + l2Sq ℓ g + l2Sq ℓ ψ ≤
          (1 / A) * norm1Sq A B C l ℓ φ ψ w + (1 / B) * norm1Sq A B C l ℓ φ ψ w +
            (ℓ ^ 2 / C) * norm1Sq A B C l ℓ φ ψ w := hadd
      _ ≤ ((1 / A) + (1 / B) + (1 + ℓ ^ 2) / C) * norm1Sq A B C l ℓ φ ψ w := by
          have hnorm : 0 ≤ norm1Sq A B C l ℓ φ ψ w := by linarith only [h3, mul_nonneg hC.le hh_pos]
          have hC_pos : 0 ≤ (1 / C) * norm1Sq A B C l ℓ φ ψ w := mul_nonneg (by positivity) hnorm
          have : (1 / A) + (1 / B) + (1 + ℓ ^ 2) / C =
              1 / A + 1 / B + ℓ ^ 2 / C + 1 / C := by ring
          rw [this]
          linarith only [hC_pos]
  have hnorm_ge : 0 ≤ norm1Sq A B C l ℓ φ ψ w :=
    le_trans (mul_nonneg hC.le hh_pos) h3
  have hψ_nonneg := l2Sq_nonneg hℓ.le ψ
  have hN_nonneg : 0 ≤ Nfgψ := by
    dsimp only [Nfgψ]
    exact add_nonneg (add_nonneg hf_pos hg_pos) hψ_nonneg
  have hcomb : norm2Sq ℓ φ ψ w ≤
      4 * Nfgψ + 2 * l ^ 2 * (l2Sq ℓ φ + l2Sq ℓ w) + l2Sq ℓ (deriv ψ) := by
    rw [norm2Sq]
    dsimp only [Nfgψ]
    have hsum1 := add_le_add hφ'_bd hw'_bd
    have hrew : 4 * (l2Sq ℓ f + l2Sq ℓ g + l2Sq ℓ ψ) + 2 * l ^ 2 * (l2Sq ℓ φ + l2Sq ℓ w) -
        ((4 * l2Sq ℓ f + 4 * l2Sq ℓ ψ + 2 * l ^ 2 * l2Sq ℓ w) +
          (2 * l2Sq ℓ g + 2 * l ^ 2 * l2Sq ℓ φ)) = 2 * l2Sq ℓ g := by ring
    linarith only [hsum1, hrew, hg_pos]
  have hcomb2 : 4 * Nfgψ + 2 * l ^ 2 * (l2Sq ℓ φ + l2Sq ℓ w) ≤
      (16 * (1 + l ^ 2) * (1 + (2 * ℓ) ^ 2 + 2 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2)) * Nfgψ := by
    have hcoeff : 4 + 2 * l ^ 2 * (4 * ℓ ^ 2 + 8 * ℓ ^ 2 * (1 / |sinl ℓ|) ^ 2 + 8 * ℓ ^ 2) ≤
        16 * (1 + l ^ 2) * (1 + (2 * ℓ) ^ 2 + 2 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2) := by
      have hsin_nn : 0 ≤ 1 / |sinl ℓ| := by positivity
      have hs_le : (1 / |sinl ℓ|) ^ 2 ≤ (1 / |sinl ℓ| + 1) ^ 2 := by nlinarith only [hsin_nn]
      have hmul_s := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 16 * l ^ 2 * ℓ ^ 2)
      have hdiff : 16 * (1 + l ^ 2) * (1 + (2 * ℓ) ^ 2 + 2 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2) -
          (4 + 2 * l ^ 2 * (4 * ℓ ^ 2 + 8 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2 + 8 * ℓ ^ 2)) =
          12 + 64 * ℓ ^ 2 + 32 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2 + 16 * l ^ 2 + 40 * l ^ 2 * ℓ ^ 2 +
            16 * l ^ 2 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2 := by ring
      have hrem : 0 ≤ 12 + 64 * ℓ ^ 2 + 32 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2 + 16 * l ^ 2 +
          40 * l ^ 2 * ℓ ^ 2 + 16 * l ^ 2 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2 := by positivity
      linarith only [hmul_s, hdiff, hrem]
    have hstep1 := mul_le_mul_of_nonneg_left hφw_N (by positivity : 0 ≤ 2 * l ^ 2)
    have hstep2 := mul_le_mul_of_nonneg_right hcoeff hN_nonneg
    linarith only [hstep1, hstep2]
  have hψ'_bound : l2Sq ℓ (deriv ψ) ≤ (3 / C) * norm1Sq A B C l ℓ φ ψ w := by
    calc
      l2Sq ℓ (deriv ψ) = (1 / C) * (C * l2Sq ℓ (deriv ψ)) := by
        rw [← mul_assoc, one_div_mul_cancel hC.ne', one_mul]
      _ ≤ (1 / C) * norm1Sq A B C l ℓ φ ψ w := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (3 / C) * norm1Sq A B C l ℓ φ ψ w := by
        refine mul_le_mul_of_nonneg_right ?_ hnorm_ge
        rw [show (3 : ℝ) / C = 1 / C + 2 / C by ring]
        have : 0 ≤ 2 / C := by positivity
        linarith only [this]
  have hmul :
      (16 * (1 + l ^ 2) * (1 + (2 * ℓ) ^ 2 + 2 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2)) * Nfgψ ≤
      (16 * (1 + l ^ 2) * (1 + (2 * ℓ) ^ 2 + 2 * ℓ ^ 2 * (1 / |sinl ℓ| + 1) ^ 2)) *
        (((1 / A) + (1 / B) + (1 + ℓ ^ 2) / C) * norm1Sq A B C l ℓ φ ψ w) :=
    mul_le_mul_of_nonneg_left hN1 (by positivity)
  linarith only [hcomb, hcomb2, hmul, hψ'_bound]

private lemma ac_const_add {f : ℝ → ℝ} {a b c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => c + f x) a b := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval
  exact hc.add hf

private lemma integral_cosl_mul_sub_sinl {ℓ l : ℝ} (hℓ : 0 < ℓ) (hl : 0 < l)
    (hsin : Real.sin (l * ℓ) ≠ 0)
    {f g h : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 ℓ)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 ℓ)))
    (hh : MemLp h 2 (volume.restrict (Set.Ioc 0 ℓ)))
    (hfmean : ∫ x in (0)..ℓ, f x = 0) :
    ∃ φ ψ w : ℝ → ℝ, IsH01 ℓ φ ∧ IsHStar1 ℓ ψ ∧ IsHStar1 ℓ w ∧
      (fun x => deriv φ x + ψ x + l * w x) =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] f ∧
      (fun x => deriv w x - l * φ x) =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] g ∧
      deriv ψ =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] h := by
  let ψ0 : ℝ → ℝ := fun x => ∫ t in (0)..x, h t
  let cψ : ℝ := (∫ s in (0)..ℓ, ψ0 s) / ℓ
  let ψ : ℝ → ℝ := fun x => ψ0 x - cψ
  let ftilde : ℝ → ℝ := fun x => f x - ψ x
  let cosl : ℝ → ℝ := fun x => Real.cos (l * x)
  let sinl : ℝ → ℝ := fun x => Real.sin (l * x)
  let pInt : ℝ → ℝ := fun x => ftilde x * cosl x + g x * sinl x
  let qInt : ℝ → ℝ := fun x => -ftilde x * sinl x + g x * cosl x
  let P : ℝ → ℝ := fun x => ∫ t in (0)..x, pInt t
  let q0Int : ℝ := ∫ t in (0)..ℓ, qInt t
  let Q0 : ℝ := P ℓ * cosl ℓ / sinl ℓ - q0Int
  let Q : ℝ → ℝ := fun x => Q0 + ∫ t in (0)..x, qInt t
  let φ : ℝ → ℝ := fun x => P x * cosl x - Q x * sinl x
  let w : ℝ → ℝ := fun x => P x * sinl x + Q x * cosl x
  have hh_int : IntervalIntegrable h volume 0 ℓ := memLp_to_intervalIntegrable hℓ.le hh
  have hf_int : IntervalIntegrable f volume 0 ℓ := memLp_to_intervalIntegrable hℓ.le hf
  have hg_int : IntervalIntegrable g volume 0 ℓ := memLp_to_intervalIntegrable hℓ.le hg
  have hψ0_ac : AbsolutelyContinuousOnInterval ψ0 0 ℓ :=
    hh_int.absolutelyContinuousOnInterval_intervalIntegral (Set.left_mem_uIcc)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 ℓ := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => cψ) 0 ℓ :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => cψ)).contDiffOn.absolutelyContinuousOnInterval
    exact hψ0_ac.sub hc
  have hψ_memLp : MemLp ψ 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
    refine continuousOn_memLp hℓ.le ?_
    rw [← Set.uIcc_of_le hℓ.le]
    exact hψ_ac.continuousOn
  have hftilde_m : MemLp ftilde 2 (volume.restrict (Set.Ioc 0 ℓ)) := hf.sub hψ_memLp
  have hcos_ae : ContinuousOn cosl (Set.Icc 0 ℓ) := by fun_prop
  have hsin_ae : ContinuousOn sinl (Set.Icc 0 ℓ) := by fun_prop
  have hpInt_m : MemLp pInt 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
    have h1 : MemLp (fun x => ftilde x * cosl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hftilde_m) hcos_ae (fun x => Real.abs_cos_le_one (l * x))
    have h2 : MemLp (fun x => g x * sinl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hg) hsin_ae (fun x => Real.abs_sin_le_one (l * x))
    exact h1.add h2
  have hqInt_m : MemLp qInt 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
    have h1 : MemLp (fun x => -ftilde x * sinl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hftilde_m.neg) hsin_ae (fun x => Real.abs_sin_le_one (l * x))
    have h2 : MemLp (fun x => g x * cosl x) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
      memLp_mul_of_le_one hℓ.le (hg) hcos_ae (fun x => Real.abs_cos_le_one (l * x))
    exact h1.add h2
  have hpInt_int : IntervalIntegrable pInt volume 0 ℓ := memLp_to_intervalIntegrable hℓ.le hpInt_m
  have hqInt_int : IntervalIntegrable qInt volume 0 ℓ := memLp_to_intervalIntegrable hℓ.le hqInt_m
  have hP_ac : AbsolutelyContinuousOnInterval P 0 ℓ :=
    hpInt_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hQ_ac : AbsolutelyContinuousOnInterval Q 0 ℓ :=
    ac_const_add (hqInt_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc)
  have hcs := cos_sin_ac (l := l) hℓ.le
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 ℓ := (hP_ac.mul hcs.1).sub (hQ_ac.mul hcs.2)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 ℓ := (hP_ac.mul hcs.2).add (hQ_ac.mul hcs.1)
  have hψ_ae : deriv ψ =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] h := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hh_int.ae_hasDerivAt_integral] with x hdx hx
    have hx' : x ∈ Set.uIcc 0 ℓ := by
      rw [Set.uIcc_of_le hℓ.le]; exact Set.Ioc_subset_Icc_self hx
    have hd0 : HasDerivAt ψ0 (h x) x := hdx hx' 0 Set.left_mem_uIcc
    exact (hd0.sub_const cψ).deriv
  have hφ_ae : deriv φ =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] (fun x => f x - ψ x - l * w x) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hpInt_int.ae_hasDerivAt_integral, hqInt_int.ae_hasDerivAt_integral] with
        x hdpx hdqx hx
    have hx' : x ∈ Set.uIcc 0 ℓ := by
      rw [Set.uIcc_of_le hℓ.le]; exact Set.Ioc_subset_Icc_self hx
    have hdP : HasDerivAt P (pInt x) x := hdpx hx' 0 Set.left_mem_uIcc
    have hdQ : HasDerivAt Q (qInt x) x := (hdqx hx' 0 Set.left_mem_uIcc).const_add Q0
    have hdc : HasDerivAt cosl (-l * sinl x) x := by
      refine ((Real.hasDerivAt_cos (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [sinl]; ring
    have hds : HasDerivAt sinl (l * cosl x) x := by
      refine ((Real.hasDerivAt_sin (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [cosl]; ring
    have htrig := Real.sin_sq_add_cos_sq (l * x)
    have hdφ : HasDerivAt φ (f x - ψ x - l * w x) x := by
      refine ((hdP.mul hdc).sub (hdQ.mul hds)).congr_deriv ?_
      dsimp only [pInt, qInt, ftilde, w, cosl, sinl]
      calc
        ((f x - ψ x) * Real.cos (l * x) + g x * Real.sin (l * x)) * Real.cos (l * x) +
            P x * (-l * Real.sin (l * x)) -
            ((-(f x - ψ x) * Real.sin (l * x) + g x * Real.cos (l * x)) * Real.sin (l * x) +
              Q x * (l * Real.cos (l * x)))
          = (f x - ψ x) * (Real.sin (l * x) ^ 2 + Real.cos (l * x) ^ 2) -
              l * (P x * Real.sin (l * x) + Q x * Real.cos (l * x)) := by ring
        _ = (f x - ψ x) * 1 - l * (P x * Real.sin (l * x) + Q x * Real.cos (l * x)) := by
            rw [htrig]
        _ = f x - ψ x - l * (P x * Real.sin (l * x) + Q x * Real.cos (l * x)) := by ring
    exact hdφ.deriv
  have hw_ae : deriv w =ᵐ[volume.restrict (Set.Ioc 0 ℓ)] (fun x => g x + l * φ x) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hpInt_int.ae_hasDerivAt_integral, hqInt_int.ae_hasDerivAt_integral] with
        x hdpx hdqx hx
    have hx' : x ∈ Set.uIcc 0 ℓ := by
      rw [Set.uIcc_of_le hℓ.le]; exact Set.Ioc_subset_Icc_self hx
    have hdP : HasDerivAt P (pInt x) x := hdpx hx' 0 Set.left_mem_uIcc
    have hdQ : HasDerivAt Q (qInt x) x := (hdqx hx' 0 Set.left_mem_uIcc).const_add Q0
    have hdc : HasDerivAt cosl (-l * sinl x) x := by
      refine ((Real.hasDerivAt_cos (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [sinl]; ring
    have hds : HasDerivAt sinl (l * cosl x) x := by
      refine ((Real.hasDerivAt_sin (l * x)).comp x ((hasDerivAt_id x).const_mul l)).congr_deriv ?_
      dsimp only [cosl]; ring
    have htrig := Real.sin_sq_add_cos_sq (l * x)
    have hdw : HasDerivAt w (g x + l * φ x) x := by
      refine ((hdP.mul hds).add (hdQ.mul hdc)).congr_deriv ?_
      dsimp only [pInt, qInt, ftilde, φ, cosl, sinl]
      calc
        ((f x - ψ x) * Real.cos (l * x) + g x * Real.sin (l * x)) * Real.sin (l * x) +
            P x * (l * Real.cos (l * x)) +
            ((-(f x - ψ x) * Real.sin (l * x) + g x * Real.cos (l * x)) * Real.cos (l * x) +
              Q x * (-l * Real.sin (l * x)))
          = g x * (Real.sin (l * x) ^ 2 + Real.cos (l * x) ^ 2) +
              l * (P x * Real.cos (l * x) - Q x * Real.sin (l * x)) := by ring
        _ = g x * 1 + l * (P x * Real.cos (l * x) - Q x * Real.sin (l * x)) := by rw [htrig]
        _ = g x + l * (P x * Real.cos (l * x) - Q x * Real.sin (l * x)) := by ring
    exact hdw.deriv
  have hφ_m : MemLp φ 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
    refine continuousOn_memLp hℓ.le ?_; rw [← Set.uIcc_of_le hℓ.le]; exact hφ_ac.continuousOn
  have hw_m : MemLp w 2 (volume.restrict (Set.Ioc 0 ℓ)) := by
    refine continuousOn_memLp hℓ.le ?_; rw [← Set.uIcc_of_le hℓ.le]; exact hw_ac.continuousOn
  have hφ'_m : MemLp (deriv φ) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
    ((hf.sub hψ_memLp).sub (hw_m.const_mul l)).ae_eq hφ_ae.symm
  have hw'_m : MemLp (deriv w) 2 (volume.restrict (Set.Ioc 0 ℓ)) :=
    (hg.add (hφ_m.const_mul l)).ae_eq hw_ae.symm
  have hψ'_m : MemLp (deriv ψ) 2 (volume.restrict (Set.Ioc 0 ℓ)) := hh.ae_eq hψ_ae.symm
  have hφ0 : φ 0 = 0 := by simp [φ, P, cosl, sinl]
  have hφℓ : φ ℓ = 0 := by
    simp only [φ, Q, Q0, q0Int, sinl, cosl]
    rw [sub_add_cancel, div_mul_cancel₀ _ hsin, sub_self]
  have hψ_int : ∫ x in (0)..ℓ, ψ x = 0 := by
    have hψ0c : ContinuousOn ψ0 (Set.uIcc 0 ℓ) := hψ0_ac.continuousOn
    rw [intervalIntegral.integral_sub hψ0c.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    simp only [cψ]
    field_simp [hℓ.ne']
    ring
  have hw_int : ∫ x in (0)..ℓ, w x = 0 := by
    have hderiv_int : ∫ x in (0)..ℓ, deriv φ x = 0 := by
      rw [hφ_ac.integral_deriv_eq_sub, hφ0, hφℓ, sub_zero]
    have heq_int : ∫ x in (0)..ℓ, deriv φ x = ∫ x in (0)..ℓ, (f x - ψ x - l * w x) := by
      rw [intervalIntegral.integral_of_le hℓ.le, intervalIntegral.integral_of_le hℓ.le]
      exact integral_congr_ae hφ_ae
    have hw_c : IntervalIntegrable w volume 0 ℓ := memLp_to_intervalIntegrable hℓ.le hw_m
    have hψ_c : IntervalIntegrable ψ volume 0 ℓ := memLp_to_intervalIntegrable hℓ.le hψ_memLp
    rw [heq_int, intervalIntegral.integral_sub (hf_int.sub hψ_c) (hw_c.const_mul l),
      intervalIntegral.integral_sub hf_int hψ_c, hfmean, hψ_int, sub_zero, zero_sub,
      intervalIntegral.integral_const_mul] at hderiv_int
    nlinarith [hderiv_int]
  refine ⟨φ, ψ, w, ⟨⟨hφ_ac, hφ'_m⟩, hφ0, hφℓ⟩, ⟨⟨hψ_ac, hψ'_m⟩, hψ_int⟩,
    ⟨⟨hw_ac, hw'_m⟩, hw_int⟩, ?_, ?_, hψ_ae⟩
  · filter_upwards [hφ_ae] with x hx
    rw [hx]; ring
  · filter_upwards [hw_ae] with x hx
    rw [hx]; ring

private lemma norm1Sq_eq_triple {ℓ A B C l : ℝ} (φ ψ w : ℝ → ℝ) :
    norm1Sq A B C l ℓ φ ψ w =
      A * l2Sq ℓ (fun x => deriv φ x + ψ x + l * w x) +
        B * l2Sq ℓ (fun x => deriv w x - l * φ x) + C * l2Sq ℓ (deriv ψ) := rfl

private lemma cauchy_implies_lp {ℓ A B C l : ℝ} (hℓ : 0 < ℓ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hl : 0 < l) (hsin : Real.sin (l * ℓ) ≠ 0)
    (φs ψs ws : ℕ → ℝ → ℝ)
    (hφs : ∀ n, IsH01 ℓ (φs n)) (hψs : ∀ n, IsHStar1 ℓ (ψs n)) (hws : ∀ n, IsHStar1 ℓ (ws n))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      norm1Sq A B C l ℓ (φs m - φs n) (ψs m - ψs n) (ws m - ws n) < ε) :
    ∃ φ ψ w : ℝ → ℝ, IsH01 ℓ φ ∧ IsHStar1 ℓ ψ ∧ IsHStar1 ℓ w ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        norm1Sq A B C l ℓ (φs n - φ) (ψs n - ψ) (ws n - w) < ε := by
  let μ := volume.restrict (Set.Ioc 0 ℓ)
  let F : ℕ → ℝ → ℝ := fun n x => deriv (φs n) x + ψs n x + l * ws n x
  let G : ℕ → ℝ → ℝ := fun n x => deriv (ws n) x - l * φs n x
  let H : ℕ → ℝ → ℝ := fun n => deriv (ψs n)
  have hF_m : ∀ n, MemLp (F n) 2 μ := fun n =>
    ((hφs n).1.2.add (isH1_memLp hℓ.le (hψs n).1)).add
      ((isH1_memLp hℓ.le (hws n).1).const_mul l)
  have hG_m : ∀ n, MemLp (G n) 2 μ := fun n =>
    (hws n).1.2.sub ((hφs n).1.2.const_mul l |> fun _ => (isH1_memLp hℓ.le (hφs n).1).const_mul l)
  have hH_m : ∀ n, MemLp (H n) 2 μ := fun n => (hψs n).1.2
  let FLp : ℕ → Lp ℝ 2 μ := fun n => (hF_m n).toLp (F n)
  let GLp : ℕ → Lp ℝ 2 μ := fun n => (hG_m n).toLp (G n)
  let HLp : ℕ → Lp ℝ 2 μ := fun n => (hH_m n).toLp (H n)
  have hdiff_F : ∀ m n, (fun x => deriv (φs m - φs n) x + (ψs m - ψs n) x + l * (ws m - ws n) x) =ᵐ[μ]
      (F m - F n) := by
    intro m n
    filter_upwards [memLp_sub_deriv hℓ (hφs m).1 (hφs n).1] with x hx
    simp only [F, Pi.sub_apply, hx]
    ring
  have hdiff_G : ∀ m n, (fun x => deriv (ws m - ws n) x - l * (φs m - φs n) x) =ᵐ[μ]
      (G m - G n) := by
    intro m n
    filter_upwards [memLp_sub_deriv hℓ (hws m).1 (hws n).1] with x hx
    simp only [G, Pi.sub_apply, hx]
    ring
  have hdiff_H : ∀ m n, deriv (ψs m - ψs n) =ᵐ[μ] (H m - H n) := fun m n =>
    memLp_sub_deriv hℓ (hψs m).1 (hψs n).1
  have hnorm_diff : ∀ m n, norm1Sq A B C l ℓ (φs m - φs n) (ψs m - ψs n) (ws m - ws n) =
      A * ‖FLp m - FLp n‖ ^ 2 + B * ‖GLp m - GLp n‖ ^ 2 + C * ‖HLp m - HLp n‖ ^ 2 := by
    intro m n
    rw [norm1Sq_eq_triple]
    have hF_sq : ‖FLp m - FLp n‖ ^ 2 = l2Sq ℓ (F m - F n) := by
      have : FLp m - FLp n = ((hF_m m).sub (hF_m n)).toLp (F m - F n) := by
        simpa [FLp] using (MemLp.toLp_sub (hF_m m) (hF_m n)).symm
      rw [this, l2Sq_norm_toLp hℓ.le]
    have hG_sq : ‖GLp m - GLp n‖ ^ 2 = l2Sq ℓ (G m - G n) := by
      have : GLp m - GLp n = ((hG_m m).sub (hG_m n)).toLp (G m - G n) := by
        simpa [GLp] using (MemLp.toLp_sub (hG_m m) (hG_m n)).symm
      rw [this, l2Sq_norm_toLp hℓ.le]
    have hH_sq : ‖HLp m - HLp n‖ ^ 2 = l2Sq ℓ (H m - H n) := by
      have : HLp m - HLp n = ((hH_m m).sub (hH_m n)).toLp (H m - H n) := by
        simpa [HLp] using (MemLp.toLp_sub (hH_m m) (hH_m n)).symm
      rw [this, l2Sq_norm_toLp hℓ.le]
    rw [hF_sq, hG_sq, hH_sq,
      l2Sq_congr_ae hℓ.le (hdiff_F m n),
      l2Sq_congr_ae hℓ.le (hdiff_G m n),
      l2Sq_congr_ae hℓ.le (hdiff_H m n)]
  have hF_cauchy : CauchySeq FLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (A * ε ^ 2) (mul_pos hA (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m n hm hn
    rw [hnorm_diff m n] at hlt
    have hbd : A * ‖FLp m - FLp n‖ ^ 2 < A * ε ^ 2 := by
      nlinarith [mul_nonneg hB.le (sq_nonneg ‖GLp m - GLp n‖),
        mul_nonneg hC.le (sq_nonneg ‖HLp m - HLp n‖)]
    have hsq : ‖FLp m - FLp n‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hbd hA.le
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hG_cauchy : CauchySeq GLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (B * ε ^ 2) (mul_pos hB (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m n hm hn
    rw [hnorm_diff m n] at hlt
    have hbd : B * ‖GLp m - GLp n‖ ^ 2 < B * ε ^ 2 := by
      nlinarith [mul_nonneg hA.le (sq_nonneg ‖FLp m - FLp n‖),
        mul_nonneg hC.le (sq_nonneg ‖HLp m - HLp n‖)]
    have hsq : ‖GLp m - GLp n‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hbd hB.le
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hH_cauchy : CauchySeq HLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (C * ε ^ 2) (mul_pos hC (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m n hm hn
    rw [hnorm_diff m n] at hlt
    have hbd : C * ‖HLp m - HLp n‖ ^ 2 < C * ε ^ 2 := by
      nlinarith [mul_nonneg hA.le (sq_nonneg ‖FLp m - FLp n‖),
        mul_nonneg hB.le (sq_nonneg ‖GLp m - GLp n‖)]
    have hsq : ‖HLp m - HLp n‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hbd hC.le
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨fLp, hf_tend⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  obtain ⟨gLp, hg_tend⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  obtain ⟨hLp, hh_tend⟩ := cauchySeq_tendsto_of_complete hH_cauchy
  let f : ℝ → ℝ := fLp
  let g : ℝ → ℝ := gLp
  let h : ℝ → ℝ := hLp
  have hf_m : MemLp f 2 μ := Lp.memLp fLp
  have hg_m : MemLp g 2 μ := Lp.memLp gLp
  have hh_m : MemLp h 2 μ := Lp.memLp hLp
  have hfmean : ∫ x in (0)..ℓ, f x = 0 := by
    have hF_zero : ∀ n, ∫ x in (0)..ℓ, F n x = 0 := fun n => by
      have h1 := memLp_to_intervalIntegrable hℓ.le (hφs n).1.2
      have h2 := memLp_to_intervalIntegrable hℓ.le (isH1_memLp hℓ.le (hψs n).1)
      have h3 := memLp_to_intervalIntegrable hℓ.le (isH1_memLp hℓ.le (hws n).1)
      simp only [F]
      rw [intervalIntegral.integral_add (h1.add h2) (h3.const_mul l),
        intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        (hφs n).1.1.integral_deriv_eq_sub, (hφs n).2.1, (hφs n).2.2,
        (hψs n).2, (hws n).2]
      ring
    have hf_int := memLp_to_intervalIntegrable hℓ.le hf_m
    have hdiff_bound : ∀ n, (∫ x in (0)..ℓ, f x) ^ 2 ≤ ℓ * ‖FLp n - fLp‖ ^ 2 := fun n => by
      have hF_int := memLp_to_intervalIntegrable hℓ.le (hF_m n)
      have heq : ∫ x in (0)..ℓ, (F n x - f x) = -∫ x in (0)..ℓ, f x := by
        rw [intervalIntegral.integral_sub hF_int hf_int, hF_zero n, zero_sub]
      have hcs := integral_sq_cauchy_schwarz hℓ.le (hF_int.sub hf_int)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ.le).mpr ((hF_m n).sub hf_m).integrable_sq)
      rw [heq, neg_sq, sub_zero] at hcs
      have hsq : l2Sq ℓ (F n - f) = ‖FLp n - fLp‖ ^ 2 := by
        have hfl : FLp n - fLp = ((hF_m n).sub hf_m).toLp (F n - f) := by
          have hf_eq : fLp = hf_m.toLp f := (Lp.toLp_coeFn fLp hf_m).symm
          calc
            FLp n - fLp = (hF_m n).toLp (F n) - hf_m.toLp f := by rw [← hf_eq]
            _ = ((hF_m n).sub hf_m).toLp (F n - f) := (MemLp.toLp_sub (hF_m n) hf_m).symm
        rw [hfl, l2Sq_norm_toLp hℓ.le]
      rw [← hsq]
      exact hcs
    have hlim : Filter.Tendsto (fun n => ℓ * ‖FLp n - fLp‖ ^ 2) Filter.atTop (𝓝 0) := by
      have h0' : Filter.Tendsto (fun n => ‖FLp n - fLp‖) Filter.atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hf_tend
      simpa using tendsto_const_nhds.mul (h0'.pow 2)
    have hle0 : (∫ x in (0)..ℓ, f x) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hdiff_bound
    exact eq_zero_of_pow_eq_zero (le_antisymm hle0 (sq_nonneg _))
  obtain ⟨φ, ψ, w, hφ, hψ, hw, hφeq, hweq, hψeq⟩ :=
    integral_cosl_mul_sub_sinl hℓ hl hsin hf_m hg_m hh_m hfmean
  refine ⟨φ, ψ, w, hφ, hψ, hw, fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at hf_tend hg_tend hh_tend
  obtain ⟨N1, hN1⟩ := hf_tend (Real.sqrt (ε / (3 * A))) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N2, hN2⟩ := hg_tend (Real.sqrt (ε / (3 * B))) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨N3, hN3⟩ := hh_tend (Real.sqrt (ε / (3 * C))) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h3 := hN3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [dist_eq_norm] at h1 h2 h3
  have h1sq : ‖FLp n - fLp‖ ^ 2 < ε / (3 * A) := by
    have := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  have h2sq : ‖GLp n - gLp‖ ^ 2 < ε / (3 * B) := by
    have := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  have h3sq : ‖HLp n - hLp‖ ^ 2 < ε / (3 * C) := by
    have := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  have hd1 : (fun x => deriv (φs n - φ) x + (ψs n - ψ) x + l * (ws n - w) x) =ᵐ[μ] (F n - f) := by
    filter_upwards [memLp_sub_deriv hℓ (hφs n).1 hφ.1, hφeq] with x hx1 hx2
    simp only [F, Pi.sub_apply, hx1]
    linarith [hx2]
  have hd2 : (fun x => deriv (ws n - w) x - l * (φs n - φ) x) =ᵐ[μ] (G n - g) := by
    filter_upwards [memLp_sub_deriv hℓ (hws n).1 hw.1, hweq] with x hx1 hx2
    simp only [G, Pi.sub_apply, hx1]
    linarith [hx2]
  have hd3 : deriv (ψs n - ψ) =ᵐ[μ] (H n - h) := by
    filter_upwards [memLp_sub_deriv hℓ (hψs n).1 hψ.1, hψeq] with x hx1 hx2
    simp only [H, Pi.sub_apply, hx1, hx2]
  have hf_l2 : l2Sq ℓ (F n - f) = ‖FLp n - fLp‖ ^ 2 := by
    have hfl : FLp n - fLp = ((hF_m n).sub hf_m).toLp (F n - f) := by
      have hf_eq : fLp = hf_m.toLp f := (Lp.toLp_coeFn fLp hf_m).symm
      calc
        FLp n - fLp = (hF_m n).toLp (F n) - hf_m.toLp f := by rw [← hf_eq]
        _ = ((hF_m n).sub hf_m).toLp (F n - f) := (MemLp.toLp_sub (hF_m n) hf_m).symm
    rw [hfl, l2Sq_norm_toLp hℓ.le]
  have hg_l2 : l2Sq ℓ (G n - g) = ‖GLp n - gLp‖ ^ 2 := by
    have hgl : GLp n - gLp = ((hG_m n).sub hg_m).toLp (G n - g) := by
      have hg_eq : gLp = hg_m.toLp g := (Lp.toLp_coeFn gLp hg_m).symm
      calc
        GLp n - gLp = (hG_m n).toLp (G n) - hg_m.toLp g := by rw [← hg_eq]
        _ = ((hG_m n).sub hg_m).toLp (G n - g) := (MemLp.toLp_sub (hG_m n) hg_m).symm
    rw [hgl, l2Sq_norm_toLp hℓ.le]
  have hh_l2 : l2Sq ℓ (H n - h) = ‖HLp n - hLp‖ ^ 2 := by
    have hhl : HLp n - hLp = ((hH_m n).sub hh_m).toLp (H n - h) := by
      have hh_eq : hLp = hh_m.toLp h := (Lp.toLp_coeFn hLp hh_m).symm
      calc
        HLp n - hLp = (hH_m n).toLp (H n) - hh_m.toLp h := by rw [← hh_eq]
        _ = ((hH_m n).sub hh_m).toLp (H n - h) := (MemLp.toLp_sub (hH_m n) hh_m).symm
    rw [hhl, l2Sq_norm_toLp hℓ.le]
  rw [norm1Sq_eq_triple, l2Sq_congr_ae hℓ.le hd1, l2Sq_congr_ae hℓ.le hd2,
    l2Sq_congr_ae hℓ.le hd3, hf_l2, hg_l2, hh_l2]
  have hA1 : A * ‖FLp n - fLp‖ ^ 2 < ε / 3 := by
    calc A * ‖FLp n - fLp‖ ^ 2 < A * (ε / (3 * A)) := mul_lt_mul_of_pos_left h1sq hA
      _ = ε / 3 := by field_simp [hA.ne']
  have hB1 : B * ‖GLp n - gLp‖ ^ 2 < ε / 3 := by
    calc B * ‖GLp n - gLp‖ ^ 2 < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left h2sq hB
      _ = ε / 3 := by field_simp [hB.ne']
  have hC1 : C * ‖HLp n - hLp‖ ^ 2 < ε / 3 := by
    calc C * ‖HLp n - hLp‖ ^ 2 < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left h3sq hC
      _ = ε / 3 := by field_simp [hC.ne']
  linarith

private lemma main_aux : type_of% @OMA.S_mo_187605.main := by
  intro ℓ A B C l hℓ hA hB hC hl hne
  have hsin : Real.sin (l * ℓ) ≠ 0 := sin_mul_ne_zero hℓ hl hne
  refine ⟨?_, ?_⟩
  · let K2 : ℝ := 4 * A * (1 + ℓ ^ 2 * (1 + l ^ 2)) + 2 * B * (1 + l ^ 2 * ℓ ^ 2) + C
    let Kinv : ℝ :=
      (16 * (1 + l ^ 2) * (1 + (2 * ℓ) ^ 2 + 2 * ℓ ^ 2 * (1 / |Real.sin (l * ℓ)| + 1) ^ 2)) *
        ((1 / A) + (1 / B) + (1 + ℓ ^ 2) / C) + 3 / C
    have hKinv_pos : 0 < Kinv := by positivity
    have hK2_pos : 0 < K2 := by positivity
    refine ⟨1 / Kinv, K2, by positivity, hK2_pos, fun φ ψ w hφ hψ hw => ⟨?_, ?_⟩⟩
    · have hlow := lower_bound hℓ hA hB hC hl hsin φ ψ w hφ hψ hw
      calc
        (1 / Kinv) * norm2Sq ℓ φ ψ w ≤ (1 / Kinv) * (Kinv * norm1Sq A B C l ℓ φ ψ w) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = norm1Sq A B C l ℓ φ ψ w := by field_simp [hKinv_pos.ne']
    · exact upper_bound hℓ hA hB hC φ ψ w hφ hψ hw
  · intro φs ψs ws hφs hψs hws hcauchy
    exact cauchy_implies_lp hℓ hA hB hC hl hsin φs ψs ws hφs hψs hws hcauchy

end OMA.P_mo_187605

theorem OMA.solution : type_of% @OMA.S_mo_187605.main :=
  OMA.P_mo_187605.main_aux
