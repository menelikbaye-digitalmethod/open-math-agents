import OMAStatements.S_mo_235796

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA_mo_235796

/-! ### Part 1: Complex norm identity & exact Fejér integral -/

private lemma norm_sq_exp_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      4 * (Real.sin (Real.pi * θ)) ^ 2 := by
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1 =
      Complex.exp ((Real.pi * θ : ℝ) * Complex.I) *
        (Complex.exp ((Real.pi * θ : ℝ) * Complex.I) -
          Complex.exp (-((Real.pi * θ : ℝ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2
    push_cast
    ring
  have h2 : Complex.exp ((Real.pi * θ : ℝ) * Complex.I) -
      Complex.exp (-((Real.pi * θ : ℝ) * Complex.I)) =
      (2 * Real.sin (Real.pi * θ) : ℝ) * Complex.I := by
    rw [Complex.exp_mul_I, show -((Real.pi * θ : ℝ) * Complex.I) = (-(Real.pi * θ) : ℝ) * Complex.I
      by push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ h in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (h : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hm
    let F : ℝ → ℂ := fun h => Complex.exp (c * (h : ℂ)) / c
    have hderiv : ∀ h ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (h : ℂ))) h := by
      intro h _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c h := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := h)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (h : ℂ)) * c) h := h1.cexp
      have h3 : HasDerivAt F (Complex.exp (c * (h : ℂ)) * c / c) h := h2.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at h3
    have hint : IntervalIntegrable
        (fun h : ℝ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (h : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous fun h : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (h : ℂ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp1 : Complex.exp c = 1 := by
      have hc' : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by simp only [c]; ring
      rw [hc', Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, sub_self]

private lemma fejer_eq_norm_sq_geom (n : ℕ) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.sin (Real.pi * (n : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2 =
      ‖∑ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (h : ℂ))‖ ^ 2 := by
  have hsin_pos : 0 < Real.sin (Real.pi * h) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hh.1)
      (by nlinarith [Real.pi_pos, hh.2])
  have hsin_sq_ne : (Real.sin (Real.pi * h)) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (h : ℂ))
  have hpow : ∀ j : ℕ, z ^ j = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (h : ℂ)) := fun j => by
    simp only [z, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hgeom : (∑ j ∈ Finset.range n, z ^ j) * (z - 1) = z ^ n - 1 := geom_sum_mul z n
  have hnorm : ‖∑ j ∈ Finset.range n, z ^ j‖ ^ 2 * ‖z - 1‖ ^ 2 = ‖z ^ n - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hgeom]
  have hz1 : ‖z - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * h)) ^ 2 := norm_sq_exp_sub_one h
  have hzn : ‖z ^ n - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * (n : ℝ) * h)) ^ 2 := by
    rw [hpow n, show 2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) =
      2 * Real.pi * Complex.I * (((n : ℝ) * h : ℝ) : ℂ) by push_cast; ring,
      norm_sq_exp_sub_one, show Real.pi * ((n : ℝ) * h) = Real.pi * (n : ℝ) * h by ring]
  rw [hz1, hzn] at hnorm
  have hsum_eq : (∑ j ∈ Finset.range n,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (h : ℂ))) =
      ∑ j ∈ Finset.range n, z ^ j :=
    Finset.sum_congr rfl fun j _ => (hpow j).symm
  rw [hsum_eq]
  rw [div_eq_iff hsin_sq_ne]
  linarith

private lemma fejer_integral_Ioo_one (n : ℕ) :
    ∫ h in Set.Ioo (0 : ℝ) 1,
      (Real.sin (Real.pi * (n : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2 = (n : ℝ) := by
  have hcongr : ∫ h in Set.Ioo (0 : ℝ) 1,
      (Real.sin (Real.pi * (n : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2 =
      ∫ h in Set.Ioo (0 : ℝ) 1,
        ‖∑ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (h : ℂ))‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun h hh => fejer_eq_norm_sq_geom n hh
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hexpand : ∀ h : ℝ,
      ((‖∑ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (h : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (h : ℂ)) := by
    intro h
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (l : ℂ) * (h : ℂ)) =
        -(2 * Real.pi * Complex.I * (l : ℂ) * (h : ℂ)) := by
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · have hinner : ∀ j ∈ Finset.range n,
        ∫ h in (0 : ℝ)..1, (∑ l ∈ Finset.range n,
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (h : ℂ))) = 1 := by
      intro j hj
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [integral_exp_two_pi_I_int]
        have hsub : ∀ l : ℕ, ((j : ℤ) - (l : ℤ) = 0) ↔ l = j := fun l => by omega
        simp only [hsub, Finset.sum_ite_eq', hj, ite_true]
      · intro l _
        exact (by fun_prop : Continuous fun h : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (h : ℂ))).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hinner]
    simp
  · intro j _
    exact (continuous_finsetSum _ fun l _ => by fun_prop).intervalIntegrable 0 1

private lemma fejer_integral_Ioo_pi (n : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) Real.pi, (Real.sin ((n : ℝ) * x)) ^ 2 / (Real.sin x) ^ 2 =
      Real.pi * (n : ℝ) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => (Real.sin ((n : ℝ) * x)) ^ 2 / (Real.sin x) ^ 2) Real.pi_ne_zero (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have h1 : ∫ h in (0 : ℝ)..1,
      (Real.sin ((n : ℝ) * (Real.pi * h))) ^ 2 / (Real.sin (Real.pi * h)) ^ 2 = (n : ℝ) := by
    have hrew : (fun h : ℝ => (Real.sin ((n : ℝ) * (Real.pi * h))) ^ 2 / (Real.sin (Real.pi * h)) ^ 2) =
        fun h => (Real.sin (Real.pi * (n : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2 := by
      ext h; ring_nf
    rw [hrew, intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact fejer_integral_Ioo_one n
  rw [h1] at hcomp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at hcomp ⊢
  linarith

private lemma fejer_lintegral_int (k : ℤ) :
    ∫⁻ h in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((Real.sin (Real.pi * (k : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2) =
      ENNReal.ofReal |(k : ℝ)| := by
  have hsin_eq : ∀ h : ℝ,
      (Real.sin (Real.pi * (k : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2 =
      (Real.sin (Real.pi * (k.natAbs : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2 := fun h => by
    rcases Int.natAbs_eq k with hk | hk
    · have hk' : (k : ℝ) = (k.natAbs : ℝ) := by
        rw [hk]
        simp
      rw [hk']
    · have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by
        have : (k : ℤ) = -(k.natAbs : ℤ) := by omega
        exact_mod_cast this
      rw [hk', show Real.pi * -(k.natAbs : ℝ) * h = -(Real.pi * (k.natAbs : ℝ) * h) by ring,
        Real.sin_neg, neg_sq]
  simp_rw [hsin_eq]
  have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  have hint : IntegrableOn
      (fun h : ℝ => (Real.sin (Real.pi * (k.natAbs : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hcont : Continuous fun h : ℝ =>
        ‖∑ j ∈ Finset.range k.natAbs, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (h : ℂ))‖ ^ 2 :=
      (continuous_finsetSum _ fun j _ => by fun_prop).norm.pow 2
    have hci : IntegrableOn
        (fun h : ℝ => ‖∑ j ∈ Finset.range k.natAbs,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (h : ℂ))‖ ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    refine hci.congr_fun (fun h hh => (fejer_eq_norm_sq_geom k.natAbs hh).symm) measurableSet_Ioo
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun h => div_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [fejer_integral_Ioo_one k.natAbs]

/-! ### Part 2: `fourierHat` vs `fourierCoeffOn` and Shift Parseval -/

private lemma fourierHat_eq_fourierCoeffOn (f : ℝ → ℂ) (k : ℤ) :
    OMA.S_mo_235796.fourierHat f k = fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f k := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, OMA.S_mo_235796.fourierHat]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [smul_eq_mul, mul_comm, fourier_coe_apply]
  congr 2
  push_cast
  ring

private lemma fourierHat_shift {f : ℝ → ℂ} (hf_per : Function.Periodic f 1) (h : ℝ) (k : ℤ) :
    OMA.S_mo_235796.fourierHat (fun y => f (y + h)) k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (h : ℂ)) *
        OMA.S_mo_235796.fourierHat f k := by
  unfold OMA.S_mo_235796.fourierHat
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => f u * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((u - h : ℝ) : ℂ)))
    h (a := (0 : ℝ)) (b := 1)
  simp only [zero_add, add_sub_cancel_right] at hcomp
  rw [hcomp]
  have hfactor : ∀ u : ℝ,
      f u * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((u - h : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (h : ℂ)) *
        (f u * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) := fun u => by
    rw [show -2 * Real.pi * Complex.I * (k : ℂ) * ((u - h : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) * (h : ℂ) +
        (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) by push_cast; ring,
      Complex.exp_add]
    ring
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hper : Function.Periodic
      (fun u : ℝ => f u * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) 1 := by
    intro u
    dsimp only
    rw [hf_per u]
    congr 1
    rw [show -2 * Real.pi * Complex.I * (k : ℂ) * ((u + 1 : ℝ) : ℂ) =
      (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) +
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simpa [add_comm] using hper.intervalIntegral_add_eq h 0

private lemma fourierHat_diff_shift {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) (h : ℝ) (k : ℤ) :
    OMA.S_mo_235796.fourierHat (fun y => f (y + h) - f y) k =
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (h : ℂ)) - 1) *
        OMA.S_mo_235796.fourierHat f k := by
  have hint1 : IntervalIntegrable
      (fun y : ℝ => f (y + h) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)))
      volume 0 1 :=
    ((hf_cont.comp (continuous_id.add continuous_const)).mul (by fun_prop)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun y : ℝ => f y * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)))
      volume 0 1 :=
    (hf_cont.mul (by fun_prop)).intervalIntegrable 0 1
  have hsub : OMA.S_mo_235796.fourierHat (fun y => f (y + h) - f y) k =
      OMA.S_mo_235796.fourierHat (fun y => f (y + h)) k - OMA.S_mo_235796.fourierHat f k := by
    unfold OMA.S_mo_235796.fourierHat
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub hint1 hint2
  rw [hsub, fourierHat_shift hf_per h k]
  ring

private lemma parseval_diff_shift {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) (h : ℝ) :
    ∫ y in (0 : ℝ)..1, ‖f (y + h) - f y‖ ^ 2 =
      ∑' k : ℤ, 4 * (Real.sin (Real.pi * (k : ℝ) * h)) ^ 2 * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2 := by
  have hmem : MemLp (fun y => f (y + h) - f y) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hc : Continuous fun y => f (y + h) - f y :=
      (hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC y (Set.Ioc_subset_Icc_self hy)
  have hp := tsum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hmem
  simp only [sub_zero, inv_one, one_smul] at hp
  rw [← hp]
  refine tsum_congr fun k => ?_
  rw [← fourierHat_eq_fourierCoeffOn, fourierHat_diff_shift hf_cont hf_per h k, norm_mul, mul_pow]
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (h : ℂ)) - 1‖ ^ 2 =
      4 * (Real.sin (Real.pi * (k : ℝ) * h)) ^ 2 := by
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (h : ℂ) =
      2 * Real.pi * Complex.I * (((k : ℝ) * h : ℝ) : ℂ) by push_cast; ring,
      norm_sq_exp_sub_one, show Real.pi * ((k : ℝ) * h) = Real.pi * (k : ℝ) * h by ring]
  rw [h1]

private lemma summable_sq_fourierHat {f : ℝ → ℂ} (hf_cont : Continuous f) :
    Summable fun k : ℤ => ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2 := by
  have hmem : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
    refine MemLp.of_bound hf_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC y (Set.Ioc_subset_Icc_self hy)
  have hs := (hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hmem).summable
  exact hs.congr fun k => by rw [fourierHat_eq_fourierCoeffOn]

/-! ### Part 3: Periodic `lintegral` shift & Douglas–Sobolev identity -/

private lemma lintegral_Ioc_periodic {φ : ℝ → ℝ≥0∞} (hφ : Function.Periodic φ 1)
    {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ∫⁻ x in Set.Ioc (0 : ℝ) 1, φ x = ∫⁻ h in Set.Ioc (0 : ℝ) 1, φ (y + h) := by
  have hsplit1 : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 y ∪ Set.Ioc y 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hy.1.le hy.2).symm
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) y) (Set.Ioc y 1) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hsplit2 : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (1 - y) ∪ Set.Ioc (1 - y) 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith [hy.2]) (by linarith [hy.1])).symm
  have hdisj2 : Disjoint (Set.Ioc (0 : ℝ) (1 - y)) (Set.Ioc (1 - y) 1) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  nth_rw 1 [hsplit1]
  rw [lintegral_union measurableSet_Ioc hdisj1,
    hsplit2, lintegral_union measurableSet_Ioc hdisj2, add_comm]
  have hpart1 : ∫⁻ x in Set.Ioc (0 : ℝ) y, φ x = ∫⁻ h in Set.Ioc (1 - y) 1, φ (y + h) := by
    have hcomp := (measurePreserving_add_right volume (y - 1)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (y - 1)) φ (Set.Ioc (0 : ℝ) y)
    have hpre : (fun h : ℝ => h + (y - 1)) ⁻¹' Set.Ioc 0 y = Set.Ioc (1 - y) 1 := by
      ext h
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro hh <;> constructor <;> linarith
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setLIntegral_congr_fun measurableSet_Ioc fun h _ => ?_
    have heq : y + h = (h + (y - 1)) + 1 := by ring
    rw [heq, hφ]
  have hpart2 : ∫⁻ x in Set.Ioc y 1, φ x = ∫⁻ h in Set.Ioc (0 : ℝ) (1 - y), φ (y + h) := by
    have hcomp := (measurePreserving_add_left volume y).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft y) φ (Set.Ioc y 1)
    have hpre : (fun h : ℝ => y + h) ⁻¹' Set.Ioc y 1 = Set.Ioc 0 (1 - y) := by
      ext h
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro hh <;> constructor <;> linarith
    rw [hpre] at hcomp
    exact hcomp.symm
  rw [hpart1, hpart2]

private lemma douglasIntegral_eq {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) :
    OMA.S_mo_235796.douglasIntegral f =
      4 * ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) := by
  let μ01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hmeas_xy : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal (‖f p.1 - f p.2‖ ^ 2 / (Real.sin (Real.pi * (p.1 - p.2))) ^ 2))
      (μ01.prod μ01) := by
    refine Measurable.aemeasurable ?_
    have hc1 : Continuous fun p : ℝ × ℝ => ‖f p.1 - f p.2‖ ^ 2 :=
      ((hf_cont.comp continuous_fst).sub (hf_cont.comp continuous_snd)).norm.pow 2
    have hc2 : Continuous fun p : ℝ × ℝ => (Real.sin (Real.pi * (p.1 - p.2))) ^ 2 := by fun_prop
    exact (hc1.measurable.div hc2.measurable).ennreal_ofReal
  -- Step 1: swap x and y
  have hstep1 : OMA.S_mo_235796.douglasIntegral f =
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖f x - f y‖ ^ 2 / (Real.sin (Real.pi * (x - y))) ^ 2) :=
    lintegral_lintegral_swap hmeas_xy
  -- Step 2: periodic shift x = y + h
  have hstep2 : (∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖f x - f y‖ ^ 2 / (Real.sin (Real.pi * (x - y))) ^ 2)) =
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ h in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖f (y + h) - f y‖ ^ 2 / (Real.sin (Real.pi * h)) ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    let φ : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (‖f x - f y‖ ^ 2 / (Real.sin (Real.pi * (x - y))) ^ 2)
    have hφ_per : Function.Periodic φ 1 := fun x => by
      simp only [φ, hf_per x]
      have hsin : Real.sin (Real.pi * (x + 1 - y)) = -Real.sin (Real.pi * (x - y)) := by
        rw [show Real.pi * (x + 1 - y) = Real.pi * (x - y) + Real.pi by ring, Real.sin_add_pi]
      rw [hsin, neg_sq]
    have hshift := lintegral_Ioc_periodic hφ_per hy
    simpa only [φ, add_sub_cancel_left] using hshift
  -- Step 3: swap y and h
  have hmeas_yh : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal (‖f (p.1 + p.2) - f p.1‖ ^ 2 / (Real.sin (Real.pi * p.2)) ^ 2))
      (μ01.prod μ01) := by
    refine Measurable.aemeasurable ?_
    have hc1 : Continuous fun p : ℝ × ℝ => ‖f (p.1 + p.2) - f p.1‖ ^ 2 :=
      ((hf_cont.comp (continuous_fst.add continuous_snd)).sub (hf_cont.comp continuous_fst)).norm.pow 2
    have hc2 : Continuous fun p : ℝ × ℝ => (Real.sin (Real.pi * p.2)) ^ 2 := by fun_prop
    exact (hc1.measurable.div hc2.measurable).ennreal_ofReal
  have hstep3 : (∫⁻ y in Set.Ioc (0 : ℝ) 1, ∫⁻ h in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖f (y + h) - f y‖ ^ 2 / (Real.sin (Real.pi * h)) ^ 2)) =
      ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / (Real.sin (Real.pi * h)) ^ 2) *
          (∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 2)) := by
    rw [lintegral_lintegral_swap hmeas_yh]
    nth_rw 1 [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun h _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  -- Step 4: substitute Shift Parseval and apply Tonelli (`lintegral_tsum`)
  have hstep4 : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / (Real.sin (Real.pi * h)) ^ 2) *
        (∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 2)) =
      ∑' k : ℤ, (4 * ENNReal.ofReal (‖OMA.S_mo_235796.fourierHat f k‖ ^ 2)) *
        ENNReal.ofReal ((Real.sin (Real.pi * (k : ℝ) * h)) ^ 2 / (Real.sin (Real.pi * h)) ^ 2) := by
    intro h _
    have hint : IntegrableOn (fun y => ‖f (y + h) - f y‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
      (((hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont).norm.pow 2).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _),
      ← intervalIntegral.integral_of_le (by norm_num), parseval_diff_shift hf_cont hf_per h]
    have hsum : Summable fun k : ℤ =>
        4 * (Real.sin (Real.pi * (k : ℝ) * h)) ^ 2 * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        ((summable_sq_fourierHat hf_cont).mul_left 4)
      have hs1 : (Real.sin (Real.pi * (k : ℝ) * h)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [sq_nonneg ‖OMA.S_mo_235796.fourierHat f k‖]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hstep1, hstep2, hstep3]
  rw [setLIntegral_congr_fun measurableSet_Ioo hstep4]
  rw [lintegral_tsum fun k => by fun_prop, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),
    fejer_lintegral_int k, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm |(k : ℝ)|]

end OMA_mo_235796

open OMA_mo_235796

theorem OMA.solution : type_of% @OMA.S_mo_235796.main := by
  refine ⟨fejer_integral_Ioo_pi, fun f hc hp => douglasIntegral_eq hc hp, fun f hc hp => ?_⟩
  rw [douglasIntegral_eq hc hp]
  have hbase : Summable fun k : ℤ => ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2 :=
    summable_sq_fourierHat hc
  have h4_lt : 4 * ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) < ⊤ ↔
      ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) < ⊤ := by
    constructor
    · intro h
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (by norm_num)] at h
      exact lt_irrefl ⊤ h
    · intro h
      exact ENNReal.mul_lt_top (by norm_num) h
  rw [h4_lt]
  have hsum_iff : Summable (fun k : ℤ => |(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) ↔
      ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) < ⊤ := by
    constructor
    · intro hs
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
      exact ENNReal.ofReal_lt_top
    · intro hlt
      refine summable_of_sum_le (fun k => by positivity)
        (c := (∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2)).toReal)
        fun s => ?_
      have h1 : ENNReal.ofReal (∑ k ∈ s, |(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) ≤
          ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
        exact ENNReal.sum_le_tsum s
      have h2 := ENNReal.toReal_mono hlt.ne h1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => by positivity)] at h2
  rw [← hsum_iff]
  unfold OMA.S_mo_235796.InH12
  have hadd : (fun k : ℤ => (1 + |(k : ℝ)|) * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2) =
      fun k => ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2 +
        |(k : ℝ)| * ‖OMA.S_mo_235796.fourierHat f k‖ ^ 2 := by
    ext k; ring
  rw [hadd]
  constructor
  · intro htot
    have hsub := htot.sub hbase
    simpa using hsub
  · intro hk
    exact hbase.add hk
