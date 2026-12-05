import OMAStatements.S_mo_61032

/-!
# Proof of Haraux-Jaffard observability on the unit square (MathOverflow 61032)

1. Using 1D/2D Fourier sine Parseval (via odd extension on `[-1, 1]`) and integration by parts,
   any `C²([0, 1]²)` Dirichlet eigenfunction `u` decomposes into a finite sum of sine modes
   `2 * sin(π m x) * sin(π n y)` with `m² + n² = R` and `∑ ‖c_{m,n}‖² = 1`.
2. For a `C³` product bump `Φ(x, y) = φ₁(x) * φ₂(y)` supported in `V`, we prove uniform
   diagonal lower bounds `c₁ * c₂ > 0`, `O((1 + |m - m'|)⁻³ (1 + |n - n'|)⁻³)` off-diagonal decay,
   and a uniform strict Cauchy-Schwarz gap `G(p, q)² ≤ ρ G(p, p) G(q, q)` (`ρ < 1`) for shifts
   below a fixed threshold `M₀`.
3. Jarník's 3-point identity `4 R Δ² = d₁₂ d₁₃ d₂₃` ensures clusters on `x² + y² = R` of
   cutoff `d < R^{1/3}` have size `≤ 2`, while a fixed-width octant partition bounds the
   inter-cluster row sum for `R ≥ R₀ = 8 δ⁶ + 1`.
4. For the finitely many `R < R₀`, compactness of the unit sphere and the real-analytic identity
   theorem yield a positive lower bound `c_small > 0`.
-/

namespace OMA.P61032

open MeasureTheory Complex Real intervalIntegral

open scoped Topology Interval

section SineBasis2D

private noncomputable def oddExt (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < 0 then -g (-x) else g x

private lemma oddExt_memLp {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MemLp (oddExt g) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  have hm1 : AEStronglyMeasurable (oddExt g) (volume.restrict (Set.Ioc (-1 : ℝ) 0)) := by
    have hcont : ContinuousOn (fun x : ℝ => -g (-x)) (Set.Ico (-1 : ℝ) 0) :=
      (hg.comp continuousOn_neg (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).neg
    have hcongr : Set.EqOn (oddExt g) (fun x : ℝ => -g (-x)) (Set.Ioo (-1 : ℝ) 0) :=
      fun x hx => by simp [oddExt, hx.2]
    have hmeas : AEStronglyMeasurable (oddExt g) (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
      (hcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo |>.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => (hcongr hx).symm))
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hm2 : AEStronglyMeasurable (oddExt g) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcongr : Set.EqOn (oddExt g) g (Set.Ioc (0 : ℝ) 1) :=
      fun x hx => by simp [oddExt, not_lt.mpr hx.1.le]
    exact (hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => (hcongr hx).symm))
  have hm : AEStronglyMeasurable (oddExt g) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    have hunion : Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union]; constructor <;> intro h
      · by_cases hx : x ≤ 0
        · left; exact ⟨h.1, hx⟩
        · right; exact ⟨lt_of_not_ge hx, h.2⟩
      · rcases h with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [hunion]
    exact aestronglyMeasurable_union_iff.mpr ⟨hm1, hm2⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  have hbound : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, ‖oddExt g x‖ ≤ max M 0 := by
    intro x hx
    by_cases hx0 : x < 0
    · simp only [oddExt, if_pos hx0, norm_neg]
      exact le_trans (hM ⟨-x, ⟨by linarith, by linarith [hx.1]⟩, rfl⟩) (le_max_left M 0)
    · simp only [oddExt, if_neg hx0]
      exact le_trans (hM ⟨x, ⟨not_lt.mp hx0, hx.2⟩, rfl⟩) (le_max_left M 0)
  have hfin : volume (Set.Ioc (-1 : ℝ) 1) < ⊤ := by simp [Real.volume_Ioc]
  exact MemLp.of_bound hm (max M 0) (ae_restrict_of_forall_mem measurableSet_Ioc hbound)

private lemma fourier_addCircle_two (n : ℤ) (x : ℝ) :
    (fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) : ℂ) =
      Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) := by
  have hT : (1 - (-1 : ℝ)) = 2 := by ring
  rw [fourier_coe_apply]
  congr 1
  rw [hT]
  push_cast
  ring

private lemma fourierCoeffOn_oddExt {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (n : ℤ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt g) n =
      -Complex.I * ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * ↑n * x) : ℂ) * g x := by
  rw [fourierCoeffOn_eq_integral]
  have hT : (1 - (-1 : ℝ)) = 2 := by ring
  have hf_int : IntervalIntegrable
      (fun x : ℝ => (fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) : ℂ) * oddExt g x)
      volume (-1) 1 := by
    have h1 : IntervalIntegrable
        (fun x : ℝ => Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) * (-g (-x)))
        volume (-1) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      exact (hg.comp continuousOn_neg (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).neg
    have h2 : IntervalIntegrable
        (fun x : ℝ => Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) * g x) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (Continuous.continuousOn (by fun_prop)).mul hg
    have h1' : IntervalIntegrable
        (fun x : ℝ => (fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) : ℂ) * oddExt g x)
        volume (-1) 0 := by
      refine h1.congr_ae ?_
      rw [Measure.restrict_congr_set (by rw [Set.uIoc_of_le (by norm_num)]; exact Ioo_ae_eq_Ioc.symm)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [fourier_addCircle_two, oddExt, if_pos hx.2]
    have h2' : IntervalIntegrable
        (fun x : ℝ => (fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) : ℂ) * oddExt g x)
        volume 0 1 := by
      refine h2.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [fourier_addCircle_two, oddExt, if_neg (not_lt.mpr hx.1.le)]
    exact h1'.trans h2'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (-1 : ℝ)) (b := 0) (c := 1)
    (hf_int.mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num)))
    (hf_int.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num)))
  simp_rw [smul_eq_mul] at hsplit ⊢
  rw [← hsplit]
  have hint1 : (∫ x in (-1 : ℝ)..0,
        (fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) : ℂ) * oddExt g x) =
      ∫ x in (0 : ℝ)..1, -Complex.exp (↑Real.pi * Complex.I * ↑n * ↑x) * g x := by
    have hcongr : (∫ x in (-1 : ℝ)..0,
          (fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) : ℂ) * oddExt g x) =
        ∫ x in (-1 : ℝ)..0, -Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) * g (-x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      have hx0 : x < 0 := lt_of_le_of_ne hmem.2 hx
      rw [fourier_addCircle_two, oddExt, if_pos hx0]
      ring
    rw [hcongr]
    have heq_neg : (∫ x in (-1 : ℝ)..0, -Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) * g (-x)) =
        ∫ x in (-1 : ℝ)..0, -Complex.exp (↑Real.pi * Complex.I * ↑n * ↑(-x)) * g (-x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      congr 2
      push_cast
      ring
    rw [heq_neg]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ => -Complex.exp (↑Real.pi * Complex.I * ↑n * ↑x) * g x) (a := (-1 : ℝ)) (b := 0)
    simpa using hcomp
  have hint2 : (∫ x in (0 : ℝ)..1,
        (fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) : ℂ) * oddExt g x) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) * g x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [fourier_addCircle_two, oddExt, if_neg (not_lt.mpr hmem.1.le)]
  rw [hint1, hint2]
  have hi1 : IntervalIntegrable
      (fun x : ℝ => -Complex.exp (↑Real.pi * Complex.I * ↑n * ↑x) * g x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (Continuous.continuousOn (by fun_prop)).mul hg
  have hi2 : IntervalIntegrable
      (fun x : ℝ => Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) * g x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (Continuous.continuousOn (by fun_prop)).mul hg
  rw [← intervalIntegral.integral_add hi1 hi2, hT]
  have hring : (fun x : ℝ =>
      (-Complex.exp (↑Real.pi * Complex.I * ↑n * ↑x) * g x +
        Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) * g x)) =
      fun x : ℝ => (-2 * Complex.I) * ((Real.sin (Real.pi * ↑n * x) : ℂ) * g x) := by
    ext x
    have hpos : Complex.exp (↑Real.pi * Complex.I * ↑n * ↑x) =
        (Real.cos (Real.pi * ↑n * x) : ℂ) + (Real.sin (Real.pi * ↑n * x) : ℂ) * Complex.I := by
      rw [show (↑Real.pi * Complex.I * ↑n * ↑x : ℂ) = ((Real.pi * ↑n * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hneg : Complex.exp (-↑Real.pi * Complex.I * ↑n * ↑x) =
        (Real.cos (Real.pi * ↑n * x) : ℂ) - (Real.sin (Real.pi * ↑n * x) : ℂ) * Complex.I := by
      rw [show (-↑Real.pi * Complex.I * ↑n * ↑x : ℂ) = ((-(Real.pi * ↑n * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hpos, hneg]
    ring
  rw [hring, intervalIntegral.integral_const_mul, Complex.real_smul]
  push_cast
  ring

private def intEquivOptionPNatBool : ℤ ≃ Option (ℕ+ × Bool) where
  toFun
    | 0 => none
    | Int.ofNat (k + 1) => some (⟨k + 1, Nat.succ_pos k⟩, true)
    | Int.negSucc k => some (⟨k + 1, Nat.succ_pos k⟩, false)
  invFun
    | none => 0
    | some (m, true) => (m : ℤ)
    | some (m, false) => -((m : ℤ))
  left_inv z := by
    cases z with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => rfl
    | negSucc k =>
      change -((k + 1 : ℕ) : ℤ) = Int.negSucc k
      omega
  right_inv x := by
    rcases x with _ | ⟨⟨m, hm⟩, b⟩
    · rfl
    · cases b
      · cases m with
        | zero => omega
        | succ k => rfl
      · cases m with
        | zero => omega
        | succ k => rfl

private lemma hasSum_sq_sineCoeff_1d {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    HasSum (fun m : ℕ+ =>
        2 * ‖∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * g x‖ ^ 2)
      (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := by
  have hs := hasSum_sq_fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt_memLp hg)
  have hrhs : (1 - (-1 : ℝ))⁻¹ • (∫ x in (-1 : ℝ)..1, ‖oddExt g x‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
    have hi : IntervalIntegrable (fun x : ℝ => ‖oddExt g x‖ ^ 2) volume (-1) 1 := by
      have h1 : IntervalIntegrable (fun x : ℝ => ‖oddExt g x‖ ^ 2) volume (-1) 0 := by
        have hc1 : ContinuousOn (fun x : ℝ => ‖g (-x)‖ ^ 2) (Set.uIcc (-1) 0) := by
          rw [Set.uIcc_of_le (by norm_num)]
          exact (hg.comp continuousOn_neg (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)).norm.pow 2
        refine hc1.intervalIntegrable.congr_ae ?_
        rw [Measure.restrict_congr_set (by rw [Set.uIoc_of_le (by norm_num)]; exact Ioo_ae_eq_Ioc.symm)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp [oddExt, hx.2]
      have h2 : IntervalIntegrable (fun x : ℝ => ‖oddExt g x‖ ^ 2) volume 0 1 := by
        have hc2 : ContinuousOn (fun x : ℝ => ‖g x‖ ^ 2) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact hg.norm.pow 2
        refine hc2.intervalIntegrable.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Set.uIoc_of_le zero_le_one] at hx
        simp [oddExt, not_lt.mpr hx.1.le]
      exact h1.trans h2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (-1 : ℝ)) (b := 0) (c := 1)
      (hi.mono_set (by rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num)))
      (hi.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left (by norm_num)))
    have hneg : (∫ x in (-1 : ℝ)..0, ‖oddExt g x‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
      have h1 : (∫ x in (-1 : ℝ)..0, ‖oddExt g x‖ ^ 2) = ∫ x in (-1 : ℝ)..0, ‖g (-x)‖ ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx hmem
        rw [Set.uIoc_of_le (by norm_num)] at hmem
        simp [oddExt, lt_of_le_of_ne hmem.2 hx]
      rw [h1]
      have hcomp := intervalIntegral.integral_comp_neg (fun x : ℝ => ‖g x‖ ^ 2) (a := (-1 : ℝ)) (b := 0)
      simpa using hcomp
    have hpos : (∫ x in (0 : ℝ)..1, ‖oddExt g x‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      simp [oddExt, not_lt.mpr hmem.1.le]
    rw [← hsplit, hneg, hpos, smul_eq_mul]
    ring
  rw [hrhs] at hs
  have hs' := (intEquivOptionPNatBool.symm.hasSum_iff).mpr hs
  have hzero : ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt g)
      (intEquivOptionPNatBool.symm none)‖ ^ 2 = 0 := by
    change ‖fourierCoeffOn _ (oddExt g) 0‖ ^ 2 = 0
    rw [fourierCoeffOn_oddExt hg 0]
    simp
  have hs_sub : HasSum (fun x : {o : Option (ℕ+ × Bool) // o.isSome = true} =>
      ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt g)
        (intEquivOptionPNatBool.symm x.1)‖ ^ 2) (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {o : Option (ℕ+ × Bool) | o.isSome = true}) ?_).mpr hs'
    intro o ho
    cases o with
    | none => exact False.elim (ho hzero)
    | some _ => simp
  let someEquiv : (ℕ+ × Bool) ≃ {o : Option (ℕ+ × Bool) // o.isSome = true} :=
    { toFun := fun p => ⟨some p, rfl⟩
      invFun := fun o => Option.get o.1 o.2
      left_inv := fun p => rfl
      right_inv := fun o => by
        rcases o with ⟨_ | p, hp⟩
        · simp at hp
        · rfl }
  have hs_pair : HasSum (fun p : ℕ+ × Bool =>
      ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt g)
        (intEquivOptionPNatBool.symm (some p))‖ ^ 2) (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) :=
    (someEquiv.hasSum_iff).mpr hs_sub
  have hs'' := hs_pair.prod_fiberwise fun m : ℕ+ => hasSum_fintype fun b : Bool =>
    ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt g)
      (intEquivOptionPNatBool.symm (some (m, b)))‖ ^ 2
  refine hs''.congr_fun fun m => ?_
  rw [Fintype.sum_bool]
  have htrue : ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt g)
      (intEquivOptionPNatBool.symm (some (m, true)))‖ ^ 2 =
      ‖∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * g x‖ ^ 2 := by
    change ‖fourierCoeffOn _ (oddExt g) (m : ℤ)‖ ^ 2 = _
    rw [fourierCoeffOn_oddExt hg (m : ℤ), norm_mul, norm_neg, Complex.norm_I, one_mul]
    simp
  have hfalse : ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExt g)
      (intEquivOptionPNatBool.symm (some (m, false)))‖ ^ 2 =
      ‖∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * g x‖ ^ 2 := by
    change ‖fourierCoeffOn _ (oddExt g) (-(m : ℤ))‖ ^ 2 = _
    rw [fourierCoeffOn_oddExt hg (-(m : ℤ)), norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hsin : (fun x : ℝ => (Real.sin (Real.pi * (-(m : ℤ) : ℤ) * x) : ℂ) * g x) =
        fun x : ℝ => -((Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * g x) := by
      ext x
      have harg : Real.pi * (-(m : ℤ) : ℤ) * x = -(Real.pi * (m : ℝ) * x) := by
        push_cast; ring
      rw [harg, Real.sin_neg, Complex.ofReal_neg, neg_mul]
    rw [hsin, intervalIntegral.integral_neg, norm_neg]
  rw [htrue, hfalse]
  ring

private noncomputable def sineCoeff2D (u : ℝ × ℝ → ℂ) (m n : ℕ+) : ℂ :=
  2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y)

private noncomputable def sineMode (m n : ℕ+) (p : ℝ × ℝ) : ℂ :=
  (2 : ℂ) * (Real.sin (Real.pi * (m : ℝ) * p.1) * Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ)

private lemma setIntegral_Ioo_prod_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y) := by
  have hint_Icc : IntegrableOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_Ioc : IntegrableOn f (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
    hint_Icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hprod_meas : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hprod_meas]
  have hint_prod : Integrable f
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_Ioc
  rw [MeasureTheory.integral_prod f hint_prod]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]

private lemma continuousOn_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun y : ℝ => ∫ x in (0 : ℝ)..1, f (x, y)) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  have huc : UniformContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bnd⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  have hfx0 : IntervalIntegrable (fun x => f (x, y₀)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy₀⟩)
  have hfx : IntervalIntegrable (fun x => f (x, y)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hfx hfx0]
  calc ‖∫ x in (0 : ℝ)..1, (f (x, y) - f (x, y₀))‖
      ≤ ∫ x in (0 : ℝ)..1, ‖f (x, y) - f (x, y₀)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _x in (0 : ℝ)..1, (ε / 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hfx.sub hfx0).norm
          (intervalIntegrable_const) fun x hx => ?_
        have hdp : dist (x, y) (x, y₀) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hδ, hdist⟩
        rw [← dist_eq_norm]
        exact le_of_lt (hδ_bnd (x, y) ⟨hx, hy⟩ (x, y₀) ⟨hx, hy₀⟩ hdp)
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

private lemma tsum_sq_sineCoeff_2d {u : ℝ × ℝ → ℂ}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    (∑' m : ℕ+, ∑' n : ℕ+, ‖sineCoeff2D u m n‖ ^ 2) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖u p‖ ^ 2 := by
  have hnorm_cont : ContinuousOn (fun p : ℝ × ℝ => ‖u p‖ ^ 2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := hu.norm.pow 2
  rw [setIntegral_Ioo_prod_eq hnorm_cont]
  let G : ℕ+ → ℝ → ℝ := fun m y =>
    2 * ‖∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * u (x, y)‖ ^ 2
  have hG_cont : ∀ m : ℕ+, ContinuousOn (G m) (Set.Icc (0 : ℝ) 1) := by
    intro m
    have hint_cont : ContinuousOn
        (fun y : ℝ => ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * u (x, y))
        (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_intervalIntegral_Icc
        (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) : ℂ) * u p) ?_
      exact (Continuous.continuousOn (by fun_prop)).mul hu
    exact continuousOn_const.mul (hint_cont.norm.pow 2)
  have hparse_x : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (∑' m : ℕ+, G m y) = ∫ x in (0 : ℝ)..1, ‖u (x, y)‖ ^ 2 := by
    intro y hy
    have hg : ContinuousOn (fun x => u (x, y)) (Set.Icc (0 : ℝ) 1) :=
      hu.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)
    exact (hasSum_sq_sineCoeff_1d hg).tsum_eq
  have hparse_y : ∀ m : ℕ+,
      (∑' n : ℕ+, ‖sineCoeff2D u m n‖ ^ 2) = ∫ y in (0 : ℝ)..1, G m y := by
    intro m
    let g_m : ℝ → ℂ := fun y =>
      (Real.sqrt 2 : ℂ) * ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * u (x, y)
    have hg_m : ContinuousOn g_m (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_const.mul ?_
      refine continuousOn_intervalIntegral_Icc
        (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) : ℂ) * u p) ?_
      exact (Continuous.continuousOn (by fun_prop)).mul hu
    have hpy := (hasSum_sq_sineCoeff_1d hg_m).tsum_eq
    have hG_eq : (∫ y in (0 : ℝ)..1, G m y) = ∫ y in (0 : ℝ)..1, ‖g_m y‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [G, g_m, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hG_eq, ← hpy]
    refine tsum_congr fun n => ?_
    have hint_swap :
        (∫ y in (0 : ℝ)..1, (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * g_m y) =
          (Real.sqrt 2 : ℂ) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
      have hint_xy : IntegrableOn
          (fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
            Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * u p)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        ((Continuous.continuousOn (by fun_prop)).mul hu).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
        (F := fun x y => (Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y))
        (a := 0) (b := 1) (c := 0) (d := 1)
        (hint_xy.mono_set (by
          rw [Set.uIoc_of_le zero_le_one]
          exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
      rw [hswap]
      have hpull : (fun y : ℝ => (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * g_m y) =
          fun y : ℝ => (Real.sqrt 2 : ℂ) * ∫ x in (0 : ℝ)..1,
            (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
        ext y
        simp only [g_m]
        rw [show (Real.sin (Real.pi * ↑n * y) : ℂ) * ((Real.sqrt 2 : ℂ) *
            ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * ↑m * x) : ℂ) * u (x, y)) =
            (Real.sqrt 2 : ℂ) * ((Real.sin (Real.pi * ↑n * y) : ℂ) *
              ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * ↑m * x) : ℂ) * u (x, y)) by ring]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        push_cast
        ring
      rw [hpull, intervalIntegral.integral_const_mul]
    rw [hint_swap]
    simp only [sineCoeff2D, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    ring
  have houter : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖u (x, y)‖ ^ 2) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ‖u (x, y)‖ ^ 2 := by
    have hint_xy : IntegrableOn (fun p : ℝ × ℝ => ‖u p‖ ^ 2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hnorm_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun x y => ‖u (x, y)‖ ^ 2) (a := 0) (b := 1) (c := 0) (d := 1)
      (hint_xy.mono_set (by
        rw [Set.uIoc_of_le zero_le_one]
        exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  rw [houter]
  have hy_eq : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ‖u (x, y)‖ ^ 2) =
      ∫ y in (0 : ℝ)..1, ∑' m : ℕ+, G m y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    exact (hparse_x y ⟨hy.1.le, hy.2⟩).symm
  rw [hy_eq]
  simp_rw [hparse_y]
  have hint_sum : IntegrableOn (fun y => ∑' m : ℕ+, G m y) (Set.Ioc 0 1) := by
    have hcont_rhs : ContinuousOn (fun y => ∫ x in (0 : ℝ)..1, ‖u (x, y)‖ ^ 2) (Set.Icc 0 1) :=
      continuousOn_intervalIntegral_Icc
        (hnorm_cont.comp (continuousOn_fst.prodMk continuousOn_snd) (fun p hp => ⟨hp.1, hp.2⟩))
    exact (hcont_rhs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun y hy => (hparse_x y (Set.Ioc_subset_Icc_self hy)).symm) measurableSet_Ioc
  have htonelli : (∫⁻ y in Set.Ioc (0 : ℝ) 1, ∑' m : ℕ+, ENNReal.ofReal (G m y)) =
      ∑' m : ℕ+, ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (G m y) :=
    lintegral_tsum fun m =>
      (hG_cont m |>.mono Set.Ioc_subset_Icc_self |>.aemeasurable measurableSet_Ioc).ennreal_ofReal
  have h_nn : ∀ m : ℕ+, ∀ y, 0 ≤ G m y := fun m y => by positivity
  have hlhs : ENNReal.ofReal (∫ y in (0 : ℝ)..1, ∑' m : ℕ+, G m y) =
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, ∑' m : ℕ+, ENNReal.ofReal (G m y) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint_sum
        (ae_of_all _ fun y => tsum_nonneg fun m => h_nn m y)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hsum_m : Summable (fun m : ℕ+ => G m y) := by
      have hg : ContinuousOn (fun x => u (x, y)) (Set.Icc (0 : ℝ) 1) :=
        hu.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨hx, Set.Ioc_subset_Icc_self hy⟩)
      exact (hasSum_sq_sineCoeff_1d hg).summable
    exact ENNReal.ofReal_tsum_of_nonneg (fun m => h_nn m y) hsum_m
  have hrhs_m : ∀ m : ℕ+, ENNReal.ofReal (∫ y in (0 : ℝ)..1, G m y) =
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (G m y) := by
    intro m
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal
        ((hG_cont m).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self)
        (ae_of_all _ fun y => h_nn m y)]
  have htsum_eq : ENNReal.ofReal (∫ y in (0 : ℝ)..1, ∑' m : ℕ+, G m y) =
      ∑' m : ℕ+, ENNReal.ofReal (∫ y in (0 : ℝ)..1, G m y) := by
    rw [hlhs, htonelli]
    exact tsum_congr fun m => (hrhs_m m).symm
  have hfin := congrArg ENNReal.toReal htsum_eq
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one fun y _ =>
      tsum_nonneg fun m => h_nn m y),
    ENNReal.tsum_toReal_eq (fun m => ENNReal.ofReal_ne_top)] at hfin
  symm
  convert hfin using 1
  refine tsum_congr fun m => ?_
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one fun y _ => h_nn m y)]

private lemma sin_orthog_1d (m k : ℕ+) :
    2 * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (k : ℝ) * x) =
      if m = k then 1 else 0 := by
  by_cases hmk : m = k
  · subst hmk
    rw [if_pos rfl]
    have hmul : (fun x : ℝ => (2 : ℝ) * (Real.sin (Real.pi * (m : ℝ) * x) *
        Real.sin (Real.pi * (m : ℝ) * x))) =
        fun x : ℝ => 1 - Real.cos (2 * Real.pi * (m : ℝ) * x) := by
      ext x
      have h := Real.cos_two_mul (Real.pi * (m : ℝ) * x)
      have hs := Real.sin_sq_add_cos_sq (Real.pi * (m : ℝ) * x)
      rw [show 2 * Real.pi * (m : ℝ) * x = 2 * (Real.pi * (m : ℝ) * x) by ring, h]
      nlinarith
    rw [← intervalIntegral.integral_const_mul, hmul]
    have hanti : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t - Real.sin (2 * Real.pi * (m : ℝ) * t) / (2 * Real.pi * (m : ℝ)))
          (1 - Real.cos (2 * Real.pi * (m : ℝ) * x)) x := by
      intro x _
      have hm0 : (2 * Real.pi * (m : ℝ)) ≠ 0 := by positivity
      have hd : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (m : ℝ) * t))
          (Real.cos (2 * Real.pi * (m : ℝ) * x) * (2 * Real.pi * (m : ℝ))) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_sin (2 * Real.pi * (m : ℝ) * x)).comp x
            ((hasDerivAt_id x).const_mul (2 * Real.pi * (m : ℝ)))
      exact (hasDerivAt_id x).sub (hd.div_const (2 * Real.pi * (m : ℝ))) |>.congr_deriv (by
        field_simp [hm0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    rw [mul_one, show 2 * Real.pi * (m : ℝ) = ((2 * (m : ℕ) : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp
  · rw [if_neg hmk]
    have hmul : (fun x : ℝ => (2 : ℝ) * (Real.sin (Real.pi * (m : ℝ) * x) *
        Real.sin (Real.pi * (k : ℝ) * x))) =
        fun x : ℝ => Real.cos (Real.pi * ((m : ℝ) - (k : ℝ)) * x) -
          Real.cos (Real.pi * ((m : ℝ) + (k : ℝ)) * x) := by
      ext x
      have h1 := Real.cos_sub (Real.pi * (m : ℝ) * x) (Real.pi * (k : ℝ) * x)
      have h2 := Real.cos_add (Real.pi * (m : ℝ) * x) (Real.pi * (k : ℝ) * x)
      have he1 : Real.pi * (m : ℝ) * x - Real.pi * (k : ℝ) * x =
          Real.pi * ((m : ℝ) - (k : ℝ)) * x := by ring
      have he2 : Real.pi * (m : ℝ) * x + Real.pi * (k : ℝ) * x =
          Real.pi * ((m : ℝ) + (k : ℝ)) * x := by ring
      rw [he1] at h1
      rw [he2] at h2
      linarith
    rw [← intervalIntegral.integral_const_mul, hmul]
    have hdiff : (Real.pi * ((m : ℝ) - (k : ℝ))) ≠ 0 := by
      apply mul_ne_zero Real.pi_ne_zero
      intro h
      apply hmk
      exact PNat.coe_injective (by exact_mod_cast sub_eq_zero.mp h)
    have hsum : (Real.pi * ((m : ℝ) + (k : ℝ))) ≠ 0 := by positivity
    have hanti : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ =>
            Real.sin (Real.pi * ((m : ℝ) - (k : ℝ)) * t) / (Real.pi * ((m : ℝ) - (k : ℝ))) -
            Real.sin (Real.pi * ((m : ℝ) + (k : ℝ)) * t) / (Real.pi * ((m : ℝ) + (k : ℝ))))
          (Real.cos (Real.pi * ((m : ℝ) - (k : ℝ)) * x) -
            Real.cos (Real.pi * ((m : ℝ) + (k : ℝ)) * x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun t => Real.sin (Real.pi * ((m : ℝ) - (k : ℝ)) * t))
          (Real.cos (Real.pi * ((m : ℝ) - (k : ℝ)) * x) * (Real.pi * ((m : ℝ) - (k : ℝ)))) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_sin (Real.pi * ((m : ℝ) - (k : ℝ)) * x)).comp x
            ((hasDerivAt_id x).const_mul (Real.pi * ((m : ℝ) - (k : ℝ))))
      have hd2 : HasDerivAt (fun t => Real.sin (Real.pi * ((m : ℝ) + (k : ℝ)) * t))
          (Real.cos (Real.pi * ((m : ℝ) + (k : ℝ)) * x) * (Real.pi * ((m : ℝ) + (k : ℝ)))) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_sin (Real.pi * ((m : ℝ) + (k : ℝ)) * x)).comp x
            ((hasDerivAt_id x).const_mul (Real.pi * ((m : ℝ) + (k : ℝ))))
      have hdiff' : (m : ℝ) - (k : ℝ) ≠ 0 := by
        intro h
        exact hmk (PNat.coe_injective (by exact_mod_cast sub_eq_zero.mp h))
      have hsum' : (m : ℝ) + (k : ℝ) ≠ 0 := by positivity
      exact (hd1.div_const _).sub (hd2.div_const _) |>.congr_deriv (by
        field_simp [hdiff, hsum, hdiff', hsum', Real.pi_ne_zero])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hs1 : Real.sin (Real.pi * ((m : ℝ) - (k : ℝ)) * 1) = 0 := by
      rw [mul_one, show Real.pi * ((m : ℝ) - (k : ℝ)) = (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_int_mul_pi ((m : ℤ) - (k : ℤ))
    have hs2 : Real.sin (Real.pi * ((m : ℝ) + (k : ℝ)) * 1) = 0 := by
      rw [mul_one, show Real.pi * ((m : ℝ) + (k : ℝ)) = (((m : ℕ) + (k : ℕ) : ℕ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_nat_mul_pi ((m : ℕ) + (k : ℕ))
    rw [hs1, hs2]
    simp

private lemma sineCoeff2D_mode (k l m n : ℕ+) :
    sineCoeff2D (sineMode k l) m n = if (m, n) = (k, l) then 1 else 0 := by
  simp only [sineCoeff2D, sineMode]
  have hcast : ∀ f : ℝ → ℝ, Continuous f →
      (∫ t in (0 : ℝ)..1, (f t : ℂ)) = ((∫ t in (0 : ℝ)..1, f t : ℝ) : ℂ) :=
    fun f hf => by simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 1))
  have hin : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          ((2 : ℂ) * (Real.sin (Real.pi * (k : ℝ) * x) * Real.sin (Real.pi * (l : ℝ) * y) : ℂ))) =
      ((2 * (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (k : ℝ) * x)) : ℝ) : ℂ) *
        ((∫ y in (0 : ℝ)..1, Real.sin (Real.pi * (n : ℝ) * y) * Real.sin (Real.pi * (l : ℝ) * y) : ℝ) : ℂ) := by
    intro x
    have hfn : (fun y : ℝ =>
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          ((2 : ℂ) * (Real.sin (Real.pi * (k : ℝ) * x) * Real.sin (Real.pi * (l : ℝ) * y) : ℂ))) =
        fun y : ℝ =>
          ((2 * (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (k : ℝ) * x)) : ℝ) : ℂ) *
            ((Real.sin (Real.pi * (n : ℝ) * y) * Real.sin (Real.pi * (l : ℝ) * y) : ℝ) : ℂ) := by
      ext y; push_cast; ring
    rw [hfn, intervalIntegral.integral_const_mul, hcast _ (by fun_prop)]
  simp_rw [hin, intervalIntegral.integral_mul_const]
  rw [hcast _ (by fun_prop)]
  have hcomb : (2 : ℂ) *
      (((∫ x in (0 : ℝ)..1, 2 * (Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (k : ℝ) * x)) : ℝ) : ℂ) *
        ((∫ y in (0 : ℝ)..1, Real.sin (Real.pi * (n : ℝ) * y) *
          Real.sin (Real.pi * (l : ℝ) * y) : ℝ) : ℂ)) =
      (((2 * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (k : ℝ) * x)) *
        (2 * ∫ y in (0 : ℝ)..1, Real.sin (Real.pi * (n : ℝ) * y) *
          Real.sin (Real.pi * (l : ℝ) * y)) : ℝ) : ℂ) := by
    have h2x : (∫ x in (0 : ℝ)..1, 2 * (Real.sin (Real.pi * (m : ℝ) * x) *
        Real.sin (Real.pi * (k : ℝ) * x))) =
        2 * ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (k : ℝ) * x) :=
      intervalIntegral.integral_const_mul 2 _
    rw [h2x]
    push_cast
    ring
  rw [hcomb, sin_orthog_1d m k, sin_orthog_1d n l]
  by_cases hm : m = k <;> by_cases hn : n = l <;> simp [hm, hn]

private lemma sineCoeff2D_sub_finset {u : ℝ × ℝ → ℂ}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℂ) (m n : ℕ+) :
    sineCoeff2D (fun p => u p - ∑ q ∈ S, c q * sineMode q.1 q.2 p) m n =
      sineCoeff2D u m n - if (m, n) ∈ S then c (m, n) else 0 := by
  have hint_in : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (u (x, y) - ∑ q ∈ S, c q * sineMode q.1 q.2 (x, y))) =
      (∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y)) -
      ∑ q ∈ S, c q * ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          sineMode q.1 q.2 (x, y) := by
    intro x hx
    have h1 : IntervalIntegrable
        (fun y : ℝ => (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (Continuous.continuousOn (by fun_prop)).mul
        (hu.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩))
    have h2 : ∀ q ∈ S, IntervalIntegrable
        (fun y : ℝ => (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (c q * sineMode q.1 q.2 (x, y))) volume 0 1 :=
      fun q _ => Continuous.intervalIntegrable (by unfold sineMode; fun_prop) 0 1
    have hcongr : (fun y : ℝ => (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
        (u (x, y) - ∑ q ∈ S, c q * sineMode q.1 q.2 (x, y))) =
        fun y : ℝ => ((Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y)) -
          ∑ q ∈ S, (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
            (c q * sineMode q.1 q.2 (x, y)) := by
      ext y; rw [mul_sub, Finset.mul_sum]
    have h2sum : IntervalIntegrable (fun y => ∑ q ∈ S,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (c q * sineMode q.1 q.2 (x, y))) volume 0 1 :=
      Continuous.intervalIntegrable (by unfold sineMode; fun_prop) 0 1
    rw [hcongr, intervalIntegral.integral_sub h1 h2sum,
      intervalIntegral.integral_finsetSum h2]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => by ring
  simp only [sineCoeff2D]
  have hcongr_x : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
        (u (x, y) - ∑ q ∈ S, c q * sineMode q.1 q.2 (x, y))) =
      ∫ x in (0 : ℝ)..1,
        ((∫ y in (0 : ℝ)..1,
          (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y)) -
        ∑ q ∈ S, c q * ∫ y in (0 : ℝ)..1,
          (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
            sineMode q.1 q.2 (x, y)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact hint_in x ⟨hx.1.le, hx.2⟩
  have hu_x : IntervalIntegrable
      (fun x : ℝ => ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hcont_xy : ContinuousOn (fun p : ℝ × ℝ =>
        (Real.sin (Real.pi * (m : ℝ) * p.2) * Real.sin (Real.pi * (n : ℝ) * p.1) : ℂ) *
          u (p.2, p.1)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hu.comp (continuousOn_snd.prodMk continuousOn_fst) (fun p hp => ⟨hp.2, hp.1⟩))
    exact continuousOn_intervalIntegral_Icc
      (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.2) * Real.sin (Real.pi * (n : ℝ) * p.1) : ℂ) *
        u (p.2, p.1)) hcont_xy
  have hs_x_cont : ∀ q ∈ S, ContinuousOn
      (fun x : ℝ => c q * ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          sineMode q.1 q.2 (x, y)) (Set.Icc (0 : ℝ) 1) := by
    intro q _
    refine continuousOn_const.mul (continuousOn_intervalIntegral_Icc
      (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.2) * Real.sin (Real.pi * (n : ℝ) * p.1) : ℂ) *
        sineMode q.1 q.2 (p.2, p.1)) ?_)
    exact Continuous.continuousOn (by unfold sineMode; fun_prop)
  have hs_x : ∀ q ∈ S, IntervalIntegrable
      (fun x : ℝ => c q * ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          sineMode q.1 q.2 (x, y)) volume 0 1 := by
    intro q hq
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hs_x_cont q hq
  have hs_x_sum : IntervalIntegrable (fun x : ℝ => ∑ q ∈ S, c q * ∫ y in (0 : ℝ)..1,
      (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
        sineMode q.1 q.2 (x, y)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_finsetSum S hs_x_cont
  rw [hcongr_x, intervalIntegral.integral_sub hu_x hs_x_sum,
    intervalIntegral.integral_finsetSum hs_x, mul_sub, Finset.mul_sum]
  congr 1
  have hsum_modes : (∑ q ∈ S, 2 * ∫ x in (0 : ℝ)..1, c q * ∫ y in (0 : ℝ)..1,
      (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
        sineMode q.1 q.2 (x, y)) =
      ∑ q ∈ S, c q * sineCoeff2D (sineMode q.1 q.2) m n := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [sineCoeff2D]
    ring
  rw [hsum_modes]
  simp_rw [sineCoeff2D_mode, mul_ite, mul_one, mul_zero]
  have hsum_eq : (∑ q ∈ S, if (m, n) = (q.1, q.2) then c q else 0) =
      ∑ q ∈ S, if q = (m, n) then c q else 0 :=
    Finset.sum_congr rfl fun q _ => by
      have h : ((m, n) = (q.1, q.2)) ↔ (q = (m, n)) := by
        rw [Prod.mk.eta, eq_comm]
      simp [h]
  rw [hsum_eq, Finset.sum_ite_eq']

private lemma eigenmode_coeff_eq_zero {u : ℝ × ℝ → ℂ} {lam : ℂ}
    (hu_cont : ContDiffOn ℝ 2 u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hu_bdry : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → u p = 0)
    (hu_pde : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      -(deriv (fun x : ℝ => deriv (fun t : ℝ => u (t, p.2)) x) p.1 +
        deriv (fun y : ℝ => deriv (fun t : ℝ => u (p.1, t)) y) p.2) = lam * u p)
    (m n : ℕ+) :
    (lam - (Real.pi : ℂ) ^ 2 * ((m : ℂ) ^ 2 + (n : ℂ) ^ 2)) * sineCoeff2D u m n = 0 := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_uniq : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  let ux : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ u S p (1, 0)
  let uxx : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ ux S p (1, 0)
  let uy : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ u S p (0, 1)
  let uyy : ℝ × ℝ → ℂ := fun p => fderivWithin ℝ uy S p (0, 1)
  have hux_cd : ContDiffOn ℝ 1 ux S :=
    (hu_cont.fderivWithin hS_uniq (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
  have huy_cd : ContDiffOn ℝ 1 uy S :=
    (hu_cont.fderivWithin hS_uniq (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
  have huxx_cont : ContinuousOn uxx S :=
    ((hux_cd.fderivWithin hS_uniq (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      contDiffOn_const).continuousOn
  have huyy_cont : ContinuousOn uyy S :=
    ((huy_cd.fderivWithin hS_uniq (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      contDiffOn_const).continuousOn
  have hux_cont : ContinuousOn ux S := hux_cd.continuousOn
  have huy_cont : ContinuousOn uy S := huy_cd.continuousOn
  have hderiv_x : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => u (t, y)) (ux (x, y)) (Set.Icc (0 : ℝ) 1) x := by
    intro y hy x hx
    have hf : HasFDerivWithinAt u (fderivWithin ℝ u S (x, y)) S (x, y) :=
      (hu_cont.differentiableOn (by norm_num) (x, y) (⟨hx, hy⟩ : (x, y) ∈ S)).hasFDerivWithinAt
    have hg : HasDerivWithinAt (fun t : ℝ => (t, y)) (1, 0) (Set.Icc (0 : ℝ) 1) x :=
      (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ y)
    exact hf.comp_hasDerivWithinAt x hg (fun t ht => (⟨ht, hy⟩ : (t, y) ∈ S))
  have hderiv_xx : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => ux (t, y)) (uxx (x, y)) (Set.Icc (0 : ℝ) 1) x := by
    intro y hy x hx
    have hf : HasFDerivWithinAt ux (fderivWithin ℝ ux S (x, y)) S (x, y) :=
      (hux_cd.differentiableOn (by norm_num) (x, y) (⟨hx, hy⟩ : (x, y) ∈ S)).hasFDerivWithinAt
    have hg : HasDerivWithinAt (fun t : ℝ => (t, y)) (1, 0) (Set.Icc (0 : ℝ) 1) x :=
      (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ y)
    exact hf.comp_hasDerivWithinAt x hg (fun t ht => (⟨ht, hy⟩ : (t, y) ∈ S))
  have hderiv_y : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => u (x, t)) (uy (x, y)) (Set.Icc (0 : ℝ) 1) y := by
    intro x hx y hy
    have hf : HasFDerivWithinAt u (fderivWithin ℝ u S (x, y)) S (x, y) :=
      (hu_cont.differentiableOn (by norm_num) (x, y) (⟨hx, hy⟩ : (x, y) ∈ S)).hasFDerivWithinAt
    have hg : HasDerivWithinAt (fun t : ℝ => (x, t)) (0, 1) (Set.Icc (0 : ℝ) 1) y :=
      (hasDerivWithinAt_const y _ x).prodMk (hasDerivWithinAt_id y _)
    exact hf.comp_hasDerivWithinAt y hg (fun t ht => (⟨hx, ht⟩ : (x, t) ∈ S))
  have hderiv_yy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => uy (x, t)) (uyy (x, y)) (Set.Icc (0 : ℝ) 1) y := by
    intro x hx y hy
    have hf : HasFDerivWithinAt uy (fderivWithin ℝ uy S (x, y)) S (x, y) :=
      (huy_cd.differentiableOn (by norm_num) (x, y) (⟨hx, hy⟩ : (x, y) ∈ S)).hasFDerivWithinAt
    have hg : HasDerivWithinAt (fun t : ℝ => (x, t)) (0, 1) (Set.Icc (0 : ℝ) 1) y :=
      (hasDerivWithinAt_const y _ x).prodMk (hasDerivWithinAt_id y _)
    exact hf.comp_hasDerivWithinAt y hg (fun t ht => (⟨hx, ht⟩ : (x, t) ∈ S))
  have hibp_x : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * uxx (x, y)) =
        -((Real.pi : ℂ) * (m : ℂ)) ^ 2 *
          ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * u (x, y) := by
    intro y hy
    have hsin_d : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => (Real.sin (Real.pi * (m : ℝ) * t) : ℂ))
          ((Real.pi : ℂ) * (m : ℂ) * (Real.cos (Real.pi * (m : ℝ) * x) : ℂ))
          (Set.Icc (0 : ℝ) 1) x := by
      intro x _
      have hs : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * (m : ℝ) * t))
          (Real.cos (Real.pi * (m : ℝ) * x) * (Real.pi * (m : ℝ))) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_sin (Real.pi * (m : ℝ) * x)).comp x
            ((hasDerivAt_id x).const_mul (Real.pi * (m : ℝ)))
      exact hs.ofReal_comp.hasDerivWithinAt.congr_deriv (by push_cast; ring)
    have hcos_d : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => (Real.cos (Real.pi * (m : ℝ) * t) : ℂ))
          (-((Real.pi : ℂ) * (m : ℂ) * (Real.sin (Real.pi * (m : ℝ) * x) : ℂ)))
          (Set.Icc (0 : ℝ) 1) x := by
      intro x _
      have hc : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * (m : ℝ) * t))
          (-Real.sin (Real.pi * (m : ℝ) * x) * (Real.pi * (m : ℝ))) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_cos (Real.pi * (m : ℝ) * x)).comp x
            ((hasDerivAt_id x).const_mul (Real.pi * (m : ℝ)))
      exact hc.ofReal_comp.hasDerivWithinAt.congr_deriv (by push_cast; ring)
    have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have hibp1 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (a := (0 : ℝ)) (b := 1)
      (fun x hx => by rw [hIcc] at hx ⊢; exact hderiv_xx y hy x hx)
      (fun x hx => by rw [hIcc] at hx ⊢; exact hsin_d x hx)
      (ContinuousOn.intervalIntegrable (by
        rw [hIcc]
        exact huxx_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)))
      (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun x => (Real.pi : ℂ) * (m : ℂ) * (Real.cos (Real.pi * (m : ℝ) * x) : ℂ)) volume 0 1)
    have hsin1 : Real.sin (Real.pi * (m : ℝ)) = 0 := by
      rw [mul_comm]; exact Real.sin_nat_mul_pi m
    simp only [mul_zero, Real.sin_zero, mul_one, hsin1, Complex.ofReal_zero, sub_zero] at hibp1
    have hibp2 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (a := (0 : ℝ)) (b := 1)
      (fun x hx => by rw [hIcc] at hx ⊢; exact hderiv_x y hy x hx)
      (fun x hx => by rw [hIcc] at hx ⊢; exact hcos_d x hx)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le zero_le_one]
        exact hux_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)))
      (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun x => -((Real.pi : ℂ) * (m : ℂ) * (Real.sin (Real.pi * (m : ℝ) * x) : ℂ))) volume 0 1)
    have hu0 : u (0, y) = 0 := hu_bdry (0, y) ⟨⟨le_rfl, zero_le_one⟩, hy⟩ (Or.inl rfl)
    have hu1 : u (1, y) = 0 := hu_bdry (1, y) ⟨⟨zero_le_one, le_rfl⟩, hy⟩ (Or.inr (Or.inl rfl))
    simp only [hu0, hu1, zero_mul, sub_zero] at hibp2
    have h1a : IntervalIntegrable (fun x => uxx (x, y) * (Real.sin (Real.pi * (m : ℝ) * x) : ℂ))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (huxx_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)).mul
        (Continuous.continuousOn (by fun_prop))
    have h1b : IntervalIntegrable (fun x => ux (x, y) * ((Real.pi : ℂ) * (m : ℂ) *
        (Real.cos (Real.pi * (m : ℝ) * x) : ℂ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (hux_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)).mul
        (Continuous.continuousOn (by fun_prop))
    rw [intervalIntegral.integral_add h1a h1b] at hibp1
    have h2a : IntervalIntegrable (fun x => ux (x, y) * (Real.cos (Real.pi * (m : ℝ) * x) : ℂ))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (hux_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hy⟩)).mul
        (Continuous.continuousOn (by fun_prop))
    have h2b : IntervalIntegrable (fun x => u (x, y) * -((Real.pi : ℂ) * (m : ℂ) *
        (Real.sin (Real.pi * (m : ℝ) * x) : ℂ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (hu_cont.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, hy⟩)).mul (Continuous.continuousOn (by fun_prop))
    rw [intervalIntegral.integral_add h2a h2b] at hibp2
    have hswap1 : (∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * uxx (x, y)) =
        ∫ x in (0 : ℝ)..1, uxx (x, y) * (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) :=
      intervalIntegral.integral_congr fun x _ => mul_comm _ _
    have hpull1 : (∫ x in (0 : ℝ)..1, ux (x, y) * ((Real.pi : ℂ) * (m : ℂ) *
        (Real.cos (Real.pi * (m : ℝ) * x) : ℂ))) =
        ((Real.pi : ℂ) * (m : ℂ)) *
          ∫ x in (0 : ℝ)..1, ux (x, y) * (Real.cos (Real.pi * (m : ℝ) * x) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
    have hpull2 : (∫ x in (0 : ℝ)..1, u (x, y) * -((Real.pi : ℂ) * (m : ℂ) *
        (Real.sin (Real.pi * (m : ℝ) * x) : ℂ))) =
        -((Real.pi : ℂ) * (m : ℂ)) *
          ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * u (x, y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hswap1]
    rw [hpull1] at hibp1
    rw [hpull2] at hibp2
    linear_combination hibp1 - ((Real.pi : ℂ) * (m : ℂ)) * hibp2
  have hibp_y : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uyy (x, y)) =
        -((Real.pi : ℂ) * (n : ℂ)) ^ 2 *
          ∫ y in (0 : ℝ)..1, (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
    intro x hx
    have hsin_d : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => (Real.sin (Real.pi * (n : ℝ) * t) : ℂ))
          ((Real.pi : ℂ) * (n : ℂ) * (Real.cos (Real.pi * (n : ℝ) * y) : ℂ))
          (Set.Icc (0 : ℝ) 1) y := by
      intro y _
      have hs : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * (n : ℝ) * t))
          (Real.cos (Real.pi * (n : ℝ) * y) * (Real.pi * (n : ℝ))) y := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_sin (Real.pi * (n : ℝ) * y)).comp y
            ((hasDerivAt_id y).const_mul (Real.pi * (n : ℝ)))
      exact hs.ofReal_comp.hasDerivWithinAt.congr_deriv (by push_cast; ring)
    have hcos_d : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => (Real.cos (Real.pi * (n : ℝ) * t) : ℂ))
          (-((Real.pi : ℂ) * (n : ℂ) * (Real.sin (Real.pi * (n : ℝ) * y) : ℂ)))
          (Set.Icc (0 : ℝ) 1) y := by
      intro y _
      have hc : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * (n : ℝ) * t))
          (-Real.sin (Real.pi * (n : ℝ) * y) * (Real.pi * (n : ℝ))) y := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_cos (Real.pi * (n : ℝ) * y)).comp y
            ((hasDerivAt_id y).const_mul (Real.pi * (n : ℝ)))
      exact hc.ofReal_comp.hasDerivWithinAt.congr_deriv (by push_cast; ring)
    have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
    have hibp1 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (a := (0 : ℝ)) (b := 1)
      (fun y hy => by rw [hIcc] at hy ⊢; exact hderiv_yy x hx y hy)
      (fun y hy => by rw [hIcc] at hy ⊢; exact hsin_d y hy)
      (ContinuousOn.intervalIntegrable (by
        rw [hIcc]
        exact huyy_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)))
      (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun y => (Real.pi : ℂ) * (n : ℂ) * (Real.cos (Real.pi * (n : ℝ) * y) : ℂ)) volume 0 1)
    have hsin1 : Real.sin (Real.pi * (n : ℝ)) = 0 := by
      rw [mul_comm]; exact Real.sin_nat_mul_pi n
    simp only [mul_zero, Real.sin_zero, mul_one, hsin1, Complex.ofReal_zero, sub_zero] at hibp1
    have hibp2 := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (a := (0 : ℝ)) (b := 1)
      (fun y hy => by rw [hIcc] at hy ⊢; exact hderiv_y x hx y hy)
      (fun y hy => by rw [hIcc] at hy ⊢; exact hcos_d y hy)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le zero_le_one]
        exact huy_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)))
      (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun y => -((Real.pi : ℂ) * (n : ℂ) * (Real.sin (Real.pi * (n : ℝ) * y) : ℂ))) volume 0 1)
    have hu0 : u (x, 0) = 0 := hu_bdry (x, 0) ⟨hx, ⟨le_rfl, zero_le_one⟩⟩ (Or.inr (Or.inr (Or.inl rfl)))
    have hu1 : u (x, 1) = 0 := hu_bdry (x, 1) ⟨hx, ⟨zero_le_one, le_rfl⟩⟩ (Or.inr (Or.inr (Or.inr rfl)))
    simp only [hu0, hu1, zero_mul, sub_zero] at hibp2
    have h1a : IntervalIntegrable (fun y => uyy (x, y) * (Real.sin (Real.pi * (n : ℝ) * y) : ℂ))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (huyy_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)).mul
        (Continuous.continuousOn (by fun_prop))
    have h1b : IntervalIntegrable (fun y => uy (x, y) * ((Real.pi : ℂ) * (n : ℂ) *
        (Real.cos (Real.pi * (n : ℝ) * y) : ℂ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (huy_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)).mul
        (Continuous.continuousOn (by fun_prop))
    rw [intervalIntegral.integral_add h1a h1b] at hibp1
    have h2a : IntervalIntegrable (fun y => uy (x, y) * (Real.cos (Real.pi * (n : ℝ) * y) : ℂ))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (huy_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)).mul
        (Continuous.continuousOn (by fun_prop))
    have h2b : IntervalIntegrable (fun y => u (x, y) * -((Real.pi : ℂ) * (n : ℂ) *
        (Real.sin (Real.pi * (n : ℝ) * y) : ℂ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (hu_cont.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨hx, hy⟩)).mul (Continuous.continuousOn (by fun_prop))
    rw [intervalIntegral.integral_add h2a h2b] at hibp2
    have hswap1 : (∫ y in (0 : ℝ)..1, (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uyy (x, y)) =
        ∫ y in (0 : ℝ)..1, uyy (x, y) * (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) :=
      intervalIntegral.integral_congr fun y _ => mul_comm _ _
    have hpull1 : (∫ y in (0 : ℝ)..1, uy (x, y) * ((Real.pi : ℂ) * (n : ℂ) *
        (Real.cos (Real.pi * (n : ℝ) * y) : ℂ))) =
        ((Real.pi : ℂ) * (n : ℂ)) *
          ∫ y in (0 : ℝ)..1, uy (x, y) * (Real.cos (Real.pi * (n : ℝ) * y) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    have hpull2 : (∫ y in (0 : ℝ)..1, u (x, y) * -((Real.pi : ℂ) * (n : ℂ) *
        (Real.sin (Real.pi * (n : ℝ) * y) : ℂ))) =
        -((Real.pi : ℂ) * (n : ℂ)) *
          ∫ y in (0 : ℝ)..1, (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [hswap1]
    rw [hpull1] at hibp1
    rw [hpull2] at hibp2
    linear_combination hibp1 - ((Real.pi : ℂ) * (n : ℂ)) * hibp2
  have hpde_int : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      -(uxx (x, y) + uyy (x, y)) = lam * u (x, y) := by
    intro x hx y hy
    have hux_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ux (t, y) = deriv (fun s => u (s, y)) t := by
      intro t ht
      exact (hderiv_x y (Set.Ioo_subset_Icc_self hy) t (Set.Ioo_subset_Icc_self ht) |>.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).deriv.symm
    have huxx_eq : uxx (x, y) = deriv (fun t => deriv (fun s => u (s, y)) t) x := by
      have h1 : deriv (fun t => ux (t, y)) x = uxx (x, y) :=
        (hderiv_xx y (Set.Ioo_subset_Icc_self hy) x (Set.Ioo_subset_Icc_self hx) |>.hasDerivAt
          (Icc_mem_nhds hx.1 hx.2)).deriv
      have h2 : (fun t => ux (t, y)) =ᶠ[𝓝 x] (fun t => deriv (fun s => u (s, y)) t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact hux_eq t ht
      rw [← h1, h2.deriv_eq]
    have huy_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, uy (x, t) = deriv (fun s => u (x, s)) t := by
      intro t ht
      exact (hderiv_y x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht) |>.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).deriv.symm
    have huyy_eq : uyy (x, y) = deriv (fun t => deriv (fun s => u (x, s)) t) y := by
      have h1 : deriv (fun t => uy (x, t)) y = uyy (x, y) :=
        (hderiv_yy x (Set.Ioo_subset_Icc_self hx) y (Set.Ioo_subset_Icc_self hy) |>.hasDerivAt
          (Icc_mem_nhds hy.1 hy.2)).deriv
      have h2 : (fun t => uy (x, t)) =ᶠ[𝓝 y] (fun t => deriv (fun s => u (x, s)) t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        exact huy_eq t ht
      rw [← h1, h2.deriv_eq]
    rw [huxx_eq, huyy_eq]
    exact hu_pde (x, y) ⟨hx, hy⟩
  have hx_int : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uxx (x, y)) =
      -((Real.pi : ℂ) * (m : ℂ)) ^ 2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
    have hint_xy : IntegrableOn
        (fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uxx p) S :=
      ((Continuous.continuousOn (by fun_prop)).mul huxx_cont).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun x y => (Real.sin (Real.pi * (m : ℝ) * x) *
        Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uxx (x, y))
      (hint_xy.mono_set (by
        rw [Set.uIoc_of_le zero_le_one]
        exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))]
    have hcongr_y : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uxx (x, y)) =
        ∫ y in (0 : ℝ)..1, (-((Real.pi : ℂ) * (m : ℂ)) ^ 2) *
          ((Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
            ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * u (x, y)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [Set.uIoc_of_le zero_le_one] at hy
      have hpull : (fun x : ℝ => (Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uxx (x, y)) =
          fun x : ℝ => (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
            ((Real.sin (Real.pi * (m : ℝ) * x) : ℂ) * uxx (x, y)) := by
        ext x; push_cast; ring
      rw [intervalIntegral.integral_congr (fun x _ => congrFun hpull x),
        intervalIntegral.integral_const_mul, hibp_x y ⟨hy.1.le, hy.2⟩]
      ring
    rw [hcongr_y, intervalIntegral.integral_const_mul]
    congr 1
    have hint_u : IntegrableOn
        (fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * u p) S :=
      ((Continuous.continuousOn (by fun_prop)).mul hu_cont.continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun x y => (Real.sin (Real.pi * (m : ℝ) * x) *
        Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y))
      (hint_u.mono_set (by
        rw [Set.uIoc_of_le zero_le_one]
        exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    push_cast; ring
  have hy_int : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uyy (x, y)) =
      -((Real.pi : ℂ) * (n : ℂ)) ^ 2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
    have hcongr_x : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uyy (x, y)) =
        ∫ x in (0 : ℝ)..1, (-((Real.pi : ℂ) * (n : ℂ)) ^ 2) *
          ((Real.sin (Real.pi * (m : ℝ) * x) : ℂ) *
            ∫ y in (0 : ℝ)..1, (Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hpull : (fun y : ℝ => (Real.sin (Real.pi * (m : ℝ) * x) *
          Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uyy (x, y)) =
          fun y : ℝ => (Real.sin (Real.pi * (m : ℝ) * x) : ℂ) *
            ((Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uyy (x, y)) := by
        ext y; push_cast; ring
      rw [intervalIntegral.integral_congr (fun y _ => congrFun hpull y),
        intervalIntegral.integral_const_mul, hibp_y x ⟨hx.1.le, hx.2⟩]
      ring
    rw [hcongr_x, intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    push_cast; ring
  have hpde_prod :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (-(uxx (x, y) + uyy (x, y)))) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (lam * u (x, y)) := by
    rw [← setIntegral_Ioo_prod_eq
        (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * (-(uxx p + uyy p)))
        ((Continuous.continuousOn (by fun_prop)).mul ((huxx_cont.add huyy_cont).neg)),
      ← setIntegral_Ioo_prod_eq
        (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * (lam * u p))
        ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.mul hu_cont.continuousOn))]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    rw [hpde_int p.1 hp.1 p.2 hp.2]
  have hpde_lhs :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (-(uxx (x, y) + uyy (x, y)))) =
      -(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uxx (x, y)) -
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * uyy (x, y)) := by
    rw [← setIntegral_Ioo_prod_eq
        (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * (-(uxx p + uyy p)))
        ((Continuous.continuousOn (by fun_prop)).mul ((huxx_cont.add huyy_cont).neg)),
      ← setIntegral_Ioo_prod_eq
        (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uxx p)
        ((Continuous.continuousOn (by fun_prop)).mul huxx_cont),
      ← setIntegral_Ioo_prod_eq
        (f := fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uyy p)
        ((Continuous.continuousOn (by fun_prop)).mul huyy_cont)]
    have hi1 : IntegrableOn (fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
        Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uxx p) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
      (((Continuous.continuousOn (by fun_prop)).mul huxx_cont).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hi2 : IntegrableOn (fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
        Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uyy p) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
      (((Continuous.continuousOn (by fun_prop)).mul huyy_cont).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hfun : (fun p : ℝ × ℝ => (Real.sin (Real.pi * (m : ℝ) * p.1) *
        Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * (-(uxx p + uyy p))) =
        fun p : ℝ × ℝ => -((Real.sin (Real.pi * (m : ℝ) * p.1) *
          Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uxx p) -
          (Real.sin (Real.pi * (m : ℝ) * p.1) *
            Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uyy p := by
      ext p; ring
    have hi1_neg : IntegrableOn (fun p : ℝ × ℝ => -((Real.sin (Real.pi * (m : ℝ) * p.1) *
        Real.sin (Real.pi * (n : ℝ) * p.2) : ℂ) * uxx p)) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := hi1.neg
    rw [hfun, integral_sub hi1_neg hi2, MeasureTheory.integral_neg]
  have hpde_rhs :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (lam * u (x, y))) =
      lam * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
    have hpull : (fun x : ℝ => ∫ y in (0 : ℝ)..1,
        (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) *
          (lam * u (x, y))) =
        fun x : ℝ => lam * ∫ y in (0 : ℝ)..1,
          (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (n : ℝ) * y) : ℂ) * u (x, y) := by
      ext x
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by ring
    rw [intervalIntegral.integral_congr (fun x _ => congrFun hpull x),
      intervalIntegral.integral_const_mul]
  rw [hpde_lhs, hx_int, hy_int, hpde_rhs] at hpde_prod
  simp only [sineCoeff2D]
  linear_combination -2 * hpde_prod

private noncomputable def circleModes (R : ℕ) : Finset (ℕ+ × ℕ+) :=
  ((Finset.Icc (1 : ℕ) R) ×ˢ (Finset.Icc (1 : ℕ) R)).attach.image
    (fun ⟨⟨a, b⟩, hab⟩ =>
      have ha : 0 < a := (Finset.mem_Icc.mp (Finset.mem_product.mp hab).1).1
      have hb : 0 < b := (Finset.mem_Icc.mp (Finset.mem_product.mp hab).2).1
      (⟨a, ha⟩, ⟨b, hb⟩)) |>.filter (fun p : ℕ+ × ℕ+ => (p.1 : ℕ) ^ 2 + (p.2 : ℕ) ^ 2 = R)

private lemma mem_circleModes {R : ℕ} {p : ℕ+ × ℕ+} :
    p ∈ circleModes R ↔ (p.1 : ℕ) ^ 2 + (p.2 : ℕ) ^ 2 = R := by
  simp only [circleModes, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Prod.exists, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨p.1, p.2, ⟨⟨p.1.pos, ?_⟩, ⟨p.2.pos, ?_⟩⟩, rfl⟩, h⟩
    · have hp1 : (p.1 : ℕ) ≤ (p.1 : ℕ) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    · have hp2 : (p.2 : ℕ) ≤ (p.2 : ℕ) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega

private lemma eigenmode_decomposition {u : ℝ × ℝ → ℂ} {lam : ℂ}
    (hu_cont : ContDiffOn ℝ 2 u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hu_bdry : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → u p = 0)
    (hu_pde : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      -(deriv (fun x : ℝ => deriv (fun t : ℝ => u (t, p.2)) x) p.1 +
        deriv (fun y : ℝ => deriv (fun t : ℝ => u (p.1, t)) y) p.2) = lam * u p)
    (hu_norm : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖u p‖ ^ 2) = 1) :
    ∃ R : ℕ, 1 ≤ R ∧
      (∑ p ∈ circleModes R, ‖sineCoeff2D u p.1 p.2‖ ^ 2) = 1 ∧
      ∀ᵐ p ∂(volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)),
        u p = ∑ q ∈ circleModes R, sineCoeff2D u q.1 q.2 * sineMode q.1 q.2 p := by
  have hparse := tsum_sq_sineCoeff_2d hu_cont.continuousOn
  rw [hu_norm] at hparse
  have hex : ∃ m₀ n₀ : ℕ+, sineCoeff2D u m₀ n₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hparse
  obtain ⟨m₀, n₀, hne⟩ := hex
  have hlam : lam = (Real.pi : ℂ) ^ 2 * ((m₀ : ℂ) ^ 2 + (n₀ : ℂ) ^ 2) := by
    have h0 := eigenmode_coeff_eq_zero hu_cont hu_bdry hu_pde m₀ n₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hne)
  let R : ℕ := (m₀ : ℕ) ^ 2 + (n₀ : ℕ) ^ 2
  have hR_pos : 1 ≤ R := by
    have hm1 : 1 ≤ (m₀ : ℕ) := m₀.pos
    dsimp [R]
    nlinarith
  have hlamR : lam = (Real.pi : ℂ) ^ 2 * (R : ℂ) := by
    rw [hlam]
    push_cast [R]
    ring
  have hsupp : ∀ m n : ℕ+, sineCoeff2D u m n ≠ 0 → (m, n) ∈ circleModes R := by
    intro m n hmn
    have h0 := eigenmode_coeff_eq_zero hu_cont hu_bdry hu_pde m n
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hmn)
    rw [hlamR] at heq
    have hpi : ((Real.pi : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hcast : ((m : ℂ) ^ 2 + (n : ℂ) ^ 2) = (R : ℂ) := mul_left_cancel₀ hpi heq.symm
    have hnat : (m : ℕ) ^ 2 + (n : ℕ) ^ 2 = R := by
      have hcast' : (((m : ℕ) ^ 2 + (n : ℕ) ^ 2 : ℕ) : ℂ) = (R : ℂ) := by
        push_cast; exact hcast
      exact_mod_cast hcast'
    exact mem_circleModes.mpr hnat
  have hnorm_sum : (∑ p ∈ circleModes R, ‖sineCoeff2D u p.1 p.2‖ ^ 2) = 1 := by
    have hrow : ∀ m : ℕ+,
        (∑' n : ℕ+, ‖sineCoeff2D u m n‖ ^ 2) =
          ∑ n ∈ (circleModes R).filter (fun q : ℕ+ × ℕ+ => q.1 = m) |>.image Prod.snd,
            ‖sineCoeff2D u m n‖ ^ 2 := by
      intro m
      rw [tsum_eq_sum]
      intro n hn
      have hnot : (m, n) ∉ circleModes R := by
        intro hmem
        apply hn
        rw [Finset.mem_image]
        exact ⟨(m, n), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
      have hz : sineCoeff2D u m n = 0 := by
        by_contra hne'
        exact hnot (hsupp m n hne')
      simp [hz]
    rw [← hparse]
    simp_rw [hrow]
    have hfin_outer :
        (∑' m : ℕ+, ∑ n ∈ ((circleModes R).filter (fun q : ℕ+ × ℕ+ => q.1 = m)).image Prod.snd,
            ‖sineCoeff2D u m n‖ ^ 2) =
          ∑ m ∈ (circleModes R).image Prod.fst,
            ∑ n ∈ ((circleModes R).filter (fun q : ℕ+ × ℕ+ => q.1 = m)).image Prod.snd,
              ‖sineCoeff2D u m n‖ ^ 2 := by
      rw [tsum_eq_sum]
      intro m hm
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_image] at hn
      obtain ⟨q, hq, _⟩ := hn
      exact False.elim (hm (Finset.mem_image.mpr ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩))
    rw [hfin_outer]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩)
      (fun p hp => by
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩⟩)
      (fun a b _ _ h => by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2)
      (fun ⟨m, n⟩ hmn => by
        rw [Finset.mem_sigma] at hmn
        obtain ⟨q, hq1, hq2⟩ := Finset.mem_image.mp hmn.2
        have hqm : q.1 = m := (Finset.mem_filter.mp hq1).2
        have hqn : q.2 = n := hq2
        exact ⟨q, (Finset.mem_filter.mp hq1).1, by simp [hqm, hqn]⟩)
      (fun p _ => rfl)
  let v : ℝ × ℝ → ℂ := fun p => u p - ∑ q ∈ circleModes R, sineCoeff2D u q.1 q.2 * sineMode q.1 q.2 p
  have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hu_cont.continuousOn.sub ?_
    refine continuousOn_finsetSum _ fun q _ => continuousOn_const.mul ?_
    unfold sineMode
    exact Continuous.continuousOn (by fun_prop)
  have hv_zero_coeff : ∀ m n : ℕ+, sineCoeff2D v m n = 0 := by
    intro m n
    rw [sineCoeff2D_sub_finset hu_cont.continuousOn (circleModes R)
      (fun q => sineCoeff2D u q.1 q.2) m n]
    by_cases hmem : (m, n) ∈ circleModes R
    · simp [hmem]
    · have hz : sineCoeff2D u m n = 0 := by
        by_contra hne'
        exact hmem (hsupp m n hne')
      simp [hmem, hz]
  have hv_int_zero : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖v p‖ ^ 2) = 0 := by
    rw [← tsum_sq_sineCoeff_2d hv_cont]
    simp [hv_zero_coeff]
  have hv_int : IntegrableOn (fun p : ℝ × ℝ => ‖v p‖ ^ 2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((hv_cont.norm.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hv_ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv_int).mp hv_int_zero
  refine ⟨R, hR_pos, hnorm_sum, ?_⟩
  filter_upwards [hv_ae] with p hp
  have hvp : v p = 0 := by
    have : ‖v p‖ = 0 := sq_eq_zero_iff.mp hp
    exact norm_eq_zero.mp this
  exact sub_eq_zero.mp hvp

end SineBasis2D

section BumpAndGram

private noncomputable def bump1D (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / ((b - a) / 3)) *
    Real.smoothTransition ((b - x) / ((b - a) / 3))

private lemma bump1D_contDiff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump1D a b) := by
  unfold bump1D
  refine (Real.smoothTransition.contDiff.comp ?_).mul (Real.smoothTransition.contDiff.comp ?_)
  · exact ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) id).sub contDiff_const).div_const _
  · exact (contDiff_const.sub (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) id)).div_const _

private lemma bump1D_nonneg (a b x : ℝ) : 0 ≤ bump1D a b x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump1D_le_one (a b x : ℝ) : bump1D a b x ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private lemma bump1D_eq_zero_of_notMem {a b : ℝ} (hab : a < b) {x : ℝ}
    (hx : x ∉ Set.Ioo a b) : bump1D a b x = 0 := by
  have hδ : 0 < (b - a) / 3 := by linarith
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hxa | hbx
  · have hle : (x - a) / ((b - a) / 3) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [bump1D, Real.smoothTransition.zero_of_nonpos hle]
  · have hle : (b - x) / ((b - a) / 3) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [bump1D, Real.smoothTransition.zero_of_nonpos hle]

private lemma bump1D_eq_one_on {a b : ℝ} (hab : a < b) {x : ℝ}
    (hx : x ∈ Set.Icc (a + (b - a) / 3) (b - (b - a) / 3)) : bump1D a b x = 1 := by
  have hδ : 0 < (b - a) / 3 := by linarith
  have h1 : 1 ≤ (x - a) / ((b - a) / 3) := (one_le_div hδ).mpr (by linarith [hx.1])
  have h2 : 1 ≤ (b - x) / ((b - a) / 3) := (one_le_div hδ).mpr (by linarith [hx.2])
  simp [bump1D, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

private lemma bump1D_zero_nhds {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    bump1D a b =ᶠ[𝓝 0] 0 ∧ bump1D a b =ᶠ[𝓝 1] 0 := by
  constructor
  · filter_upwards [IsOpen.mem_nhds isOpen_Iio ha] with x hx
    exact bump1D_eq_zero_of_notMem hab (fun h => lt_asymm hx h.1)
  · filter_upwards [IsOpen.mem_nhds isOpen_Ioi hb] with x hx
    exact bump1D_eq_zero_of_notMem hab (fun h => lt_asymm hx h.2)

private lemma bump1D_derivs_zero_at_endpoints {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    bump1D a b 0 = 0 ∧ bump1D a b 1 = 0 ∧
      deriv (bump1D a b) 0 = 0 ∧ deriv (bump1D a b) 1 = 0 ∧
      deriv (deriv (bump1D a b)) 0 = 0 ∧ deriv (deriv (bump1D a b)) 1 = 0 := by
  obtain ⟨h0, h1⟩ := bump1D_zero_nhds ha hab hb
  have hd0 : deriv (bump1D a b) =ᶠ[𝓝 0] 0 := by
    filter_upwards [h0.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq]
    simp
  have hd1 : deriv (bump1D a b) =ᶠ[𝓝 1] 0 := by
    filter_upwards [h1.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq]
    simp
  have hdd0 : deriv (deriv (bump1D a b)) 0 = 0 := by
    rw [hd0.deriv_eq]
    simp
  have hdd1 : deriv (deriv (bump1D a b)) 1 = 0 := by
    rw [hd1.deriv_eq]
    simp
  exact ⟨h0.eq_of_nhds, h1.eq_of_nhds, hd0.eq_of_nhds, hd1.eq_of_nhds, hdd0, hdd1⟩

private noncomputable def A1D (φ : ℝ → ℝ) (m m' : ℕ+) : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)

private lemma bump1D_integral_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    0 < ∫ x in (0 : ℝ)..1, bump1D a b x := by
  have hcont := (bump1D_contDiff a b).continuous
  let δ := (b - a) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : Set.Icc (a + δ) (b - δ) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle : (∫ x in (a + δ)..(b - δ), bump1D a b x) ≤ ∫ x in (0 : ℝ)..1, bump1D a b x := by
    rw [intervalIntegral.integral_of_le (by dsimp [δ]; linarith),
      intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set
      ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun x => bump1D_nonneg a b x)
      (Filter.Eventually.of_forall fun x hx =>
        Set.Ioc_subset_Ioc (by linarith) (by linarith) hx)
  have hpos : (∫ x in (a + δ)..(b - δ), bump1D a b x) = δ := by
    have hcongr : ∫ x in (a + δ)..(b - δ), bump1D a b x = ∫ _ in (a + δ)..(b - δ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by dsimp [δ]; linarith)] at hx
      exact bump1D_eq_one_on hab hx
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    dsimp [δ]; ring
  linarith

private lemma intervalIntegral_bump_cos_ibp2 {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h0 : φ 0 = 0 ∧ φ 1 = 0 ∧ deriv φ 0 = 0 ∧ deriv φ 1 = 0)
    (k : ℝ) (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * k * x)) =
      -(1 / (Real.pi * k) ^ 2) * ∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * k * x) := by
  have hk0 : Real.pi * k ≠ 0 := mul_ne_zero Real.pi_ne_zero hk
  have hdφ : ∀ x, HasDerivAt φ (deriv φ x) x :=
    fun x => (hφ.differentiable (by norm_num) x).hasDerivAt
  have hdφ' : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    exact fun x => (hcd.differentiable (by norm_num) x).hasDerivAt
  have hsin_d : ∀ x, HasDerivAt (fun t => Real.sin (Real.pi * k * t) / (Real.pi * k))
      (Real.cos (Real.pi * k * x)) x := by
    intro x
    have hd : HasDerivAt (fun t => Real.sin (Real.pi * k * t))
        (Real.cos (Real.pi * k * x) * (Real.pi * k)) x := by
      simpa only [mul_one, Function.comp_def] using
        (Real.hasDerivAt_sin (Real.pi * k * x)).comp x ((hasDerivAt_id x).const_mul (Real.pi * k))
    exact (hd.div_const (Real.pi * k)).congr_deriv (by field_simp [hk0])
  have hcos_d : ∀ x, HasDerivAt (fun t => -Real.cos (Real.pi * k * t) / (Real.pi * k))
      (Real.sin (Real.pi * k * x)) x := by
    intro x
    have hd : HasDerivAt (fun t => -Real.cos (Real.pi * k * t))
        (-(-Real.sin (Real.pi * k * x) * (Real.pi * k))) x := by
      have hd0 : HasDerivAt (fun t => Real.cos (Real.pi * k * t))
          (-Real.sin (Real.pi * k * x) * (Real.pi * k)) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_cos (Real.pi * k * x)).comp x ((hasDerivAt_id x).const_mul (Real.pi * k))
      exact hd0.neg
    exact (hd.div_const (Real.pi * k)).congr_deriv (by field_simp [hk0])
  have hibp1 := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun x _ => hdφ x) (fun x _ => hsin_d x)
    (Continuous.intervalIntegrable ((contDiff_infty_iff_deriv.mp hφ).2.continuous) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simp only [h0.1, h0.2.1, zero_mul, sub_zero] at hibp1
  have hibp2 := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun x _ => hdφ' x) (fun x _ => hcos_d x)
    (Continuous.intervalIntegrable ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simp only [h0.2.2.1, h0.2.2.2, zero_mul, sub_zero] at hibp2
  have h1a : IntervalIntegrable (fun x => deriv φ x * (Real.sin (Real.pi * k * x) / (Real.pi * k)))
      volume 0 1 := Continuous.intervalIntegrable
    (((contDiff_infty_iff_deriv.mp hφ).2.continuous).mul (by fun_prop)) 0 1
  have h1b : IntervalIntegrable (fun x => φ x * Real.cos (Real.pi * k * x)) volume 0 1 :=
    Continuous.intervalIntegrable (hφ.continuous.mul (by fun_prop)) 0 1
  rw [intervalIntegral.integral_add h1a h1b] at hibp1
  have h2a : IntervalIntegrable (fun x => deriv (deriv φ) x * (-Real.cos (Real.pi * k * x) / (Real.pi * k)))
      volume 0 1 := Continuous.intervalIntegrable
    (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous).mul (by fun_prop)) 0 1
  have h2b : IntervalIntegrable (fun x => deriv φ x * Real.sin (Real.pi * k * x)) volume 0 1 :=
    Continuous.intervalIntegrable
      (((contDiff_infty_iff_deriv.mp hφ).2.continuous).mul (by fun_prop)) 0 1
  rw [intervalIntegral.integral_add h2a h2b] at hibp2
  have hp1 : (∫ x in (0 : ℝ)..1, deriv φ x * (Real.sin (Real.pi * k * x) / (Real.pi * k))) =
      (1 / (Real.pi * k)) * ∫ x in (0 : ℝ)..1, deriv φ x * Real.sin (Real.pi * k * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hp2 : (∫ x in (0 : ℝ)..1, deriv (deriv φ) x * (-Real.cos (Real.pi * k * x) / (Real.pi * k))) =
      -(1 / (Real.pi * k)) * ∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * k * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hp1] at hibp1
  rw [hp2] at hibp2
  linear_combination hibp1 - (1 / (Real.pi * k)) * hibp2

private lemma intervalIntegral_bump_cos_ibp3 {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h0 : φ 0 = 0 ∧ φ 1 = 0 ∧ deriv φ 0 = 0 ∧ deriv φ 1 = 0 ∧
      deriv (deriv φ) 0 = 0 ∧ deriv (deriv φ) 1 = 0)
    (k : ℝ) (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * k * x)) =
      (1 / (Real.pi * k) ^ 3) *
        ∫ x in (0 : ℝ)..1, deriv (deriv (deriv φ)) x * Real.sin (Real.pi * k * x) := by
  rw [intervalIntegral_bump_cos_ibp2 hφ ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩ k hk]
  have hk0 : Real.pi * k ≠ 0 := mul_ne_zero Real.pi_ne_zero hk
  have hφ2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  have hdφ'' : ∀ x, HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) x) x :=
    fun x => (hφ2.differentiable (by norm_num) x).hasDerivAt
  have hsin_d : ∀ x, HasDerivAt (fun t => Real.sin (Real.pi * k * t) / (Real.pi * k))
      (Real.cos (Real.pi * k * x)) x := by
    intro x
    have hd : HasDerivAt (fun t => Real.sin (Real.pi * k * t))
        (Real.cos (Real.pi * k * x) * (Real.pi * k)) x := by
      simpa only [mul_one, Function.comp_def] using
        (Real.hasDerivAt_sin (Real.pi * k * x)).comp x ((hasDerivAt_id x).const_mul (Real.pi * k))
    exact (hd.div_const (Real.pi * k)).congr_deriv (by field_simp [hk0])
  have hibp3 := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun x _ => hdφ'' x) (fun x _ => hsin_d x)
    (Continuous.intervalIntegrable ((contDiff_infty_iff_deriv.mp hφ2).2.continuous) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simp only [h0.2.2.2.2.1, h0.2.2.2.2.2, zero_mul, sub_zero] at hibp3
  have h3a : IntervalIntegrable
      (fun x => deriv (deriv (deriv φ)) x * (Real.sin (Real.pi * k * x) / (Real.pi * k)))
      volume 0 1 := Continuous.intervalIntegrable
    (((contDiff_infty_iff_deriv.mp hφ2).2.continuous).mul (by fun_prop)) 0 1
  have h3b : IntervalIntegrable (fun x => deriv (deriv φ) x * Real.cos (Real.pi * k * x)) volume 0 1 :=
    Continuous.intervalIntegrable (hφ2.continuous.mul (by fun_prop)) 0 1
  rw [intervalIntegral.integral_add h3a h3b] at hibp3
  have hp3 : (∫ x in (0 : ℝ)..1,
      deriv (deriv (deriv φ)) x * (Real.sin (Real.pi * k * x) / (Real.pi * k))) =
      (1 / (Real.pi * k)) *
        ∫ x in (0 : ℝ)..1, deriv (deriv (deriv φ)) x * Real.sin (Real.pi * k * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hp3] at hibp3
  have heq : (∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * k * x)) =
      -(1 / (Real.pi * k)) *
        ∫ x in (0 : ℝ)..1, deriv (deriv (deriv φ)) x * Real.sin (Real.pi * k * x) := by
    linarith
  rw [heq]
  ring

private lemma bump1D_sin_pos_on_subinterval {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (k : ℕ+) :
    0 < ∫ x in (0 : ℝ)..1, bump1D a b x * Real.sin (Real.pi * (k : ℝ) * x) ^ 2 := by
  let δ := (b - a) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcont : Continuous (fun x => bump1D a b x * Real.sin (Real.pi * (k : ℝ) * x) ^ 2) :=
    (bump1D_contDiff a b).continuous.mul (by fun_prop)
  have hnonneg : ∀ x, 0 ≤ bump1D a b x * Real.sin (Real.pi * (k : ℝ) * x) ^ 2 :=
    fun x => mul_nonneg (bump1D_nonneg a b x) (sq_nonneg _)
  have hex : ∃ x₀ ∈ Set.Ioo (a + δ) (b - δ), Real.sin (Real.pi * (k : ℝ) * x₀) ≠ 0 := by
    let x₁ := a + δ + δ / 4
    let step := min (δ / 4) (1 / (2 * (k : ℝ)))
    let x₂ := x₁ + step
    have hx₁_mem : x₁ ∈ Set.Ioo (a + δ) (b - δ) := ⟨by dsimp [x₁]; linarith, by
      dsimp [x₁, δ]; linarith⟩
    have hx₂_mem : x₂ ∈ Set.Ioo (a + δ) (b - δ) := by
      have hs1 : 0 < step := lt_min (by linarith) (by positivity)
      have hs2 : step ≤ δ / 4 := min_le_left _ _
      exact ⟨by dsimp [x₂, x₁, δ] at hs2 ⊢; linarith, by dsimp [x₂, x₁, δ] at hs2 ⊢; linarith⟩
    by_cases h1 : Real.sin (Real.pi * (k : ℝ) * x₁) = 0
    · refine ⟨x₂, hx₂_mem, ?_⟩
      intro h2
      rw [Real.sin_eq_zero_iff] at h1 h2
      obtain ⟨m₁, hm₁⟩ := h1
      obtain ⟨m₂, hm₂⟩ := h2
      have hk_step : ((m₂ - m₁ : ℤ) : ℝ) = (k : ℝ) * step := by
        apply mul_right_cancel₀ Real.pi_ne_zero
        have hx2 : x₂ = x₁ + step := rfl
        push_cast; linarith
      have hpos : 0 < (k : ℝ) * step := mul_pos (by positivity) (lt_min (by linarith) (by positivity))
      have hle : (k : ℝ) * step ≤ 1 / 2 := by
        calc (k : ℝ) * step ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = 1 / 2 := by field_simp
      have hint_pos : 0 < m₂ - m₁ := by exact_mod_cast (hk_step.symm ▸ hpos)
      have hint_le : (1 : ℝ) ≤ ((m₂ - m₁ : ℤ) : ℝ) := by exact_mod_cast hint_pos
      linarith
    · exact ⟨x₁, hx₁_mem, h1⟩
  obtain ⟨x₀, hx₀, hsin0⟩ := hex
  have hx₀_01 : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hval_pos : 0 < bump1D a b x₀ * Real.sin (Real.pi * (k : ℝ) * x₀) ^ 2 := by
    have hx₀1 : a + δ ≤ x₀ := hx₀.1.le
    have hx₀2 : x₀ ≤ b - δ := hx₀.2.le
    dsimp [δ] at hx₀1 hx₀2
    rw [bump1D_eq_one_on hab ⟨hx₀1, hx₀2⟩, one_mul]
    exact sq_pos_of_ne_zero hsin0
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (integral_pos_iff_support_of_nonneg hnonneg
    ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)).mpr
      (by
        have hopen : IsOpen ((Function.support (fun x =>
            bump1D a b x * Real.sin (Real.pi * (k : ℝ) * x) ^ 2)) ∩ Set.Ioo (0 : ℝ) 1) :=
          (hcont.isOpen_support).inter isOpen_Ioo
        have hne : ((Function.support (fun x =>
            bump1D a b x * Real.sin (Real.pi * (k : ℝ) * x) ^ 2)) ∩ Set.Ioo (0 : ℝ) 1).Nonempty :=
          ⟨x₀, ne_of_gt hval_pos, ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩⟩
        have hpos_m : 0 < volume (Function.support (fun x =>
            bump1D a b x * Real.sin (Real.pi * (k : ℝ) * x) ^ 2) ∩ Set.Ioo (0 : ℝ) 1) :=
          hopen.measure_pos volume hne
        rw [Measure.restrict_apply' measurableSet_Ioc]
        exact lt_of_lt_of_le hpos_m
          (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self)))

private lemma bump1D_cos_strict_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (k : ℕ+) :
    |∫ x in (0 : ℝ)..1, bump1D a b x * Real.cos (Real.pi * (k : ℝ) * x)| <
      ∫ x in (0 : ℝ)..1, bump1D a b x := by
  let δ := (b - a) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hp_pos : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 < ∫ x in (0 : ℝ)..1, bump1D a b x * (1 + s * Real.cos (Real.pi * (k : ℝ) * x)) := by
    intro s hs
    have hcont : Continuous (fun x => bump1D a b x * (1 + s * Real.cos (Real.pi * (k : ℝ) * x))) :=
      (bump1D_contDiff a b).continuous.mul (by fun_prop)
    have hnonneg : ∀ x, 0 ≤ bump1D a b x * (1 + s * Real.cos (Real.pi * (k : ℝ) * x)) := by
      intro x
      refine mul_nonneg (bump1D_nonneg a b x) ?_
      have hc : -1 ≤ Real.cos (Real.pi * (k : ℝ) * x) ∧ Real.cos (Real.pi * (k : ℝ) * x) ≤ 1 :=
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      rcases hs with rfl | rfl <;> linarith
    have hex : ∃ x₀ ∈ Set.Ioo (a + δ) (b - δ),
        1 + s * Real.cos (Real.pi * (k : ℝ) * x₀) ≠ 0 := by
      let x₁ := a + δ + δ / 4
      let step := min (δ / 4) (1 / (2 * (k : ℝ)))
      let x₂ := x₁ + step
      have hx₁_mem : x₁ ∈ Set.Ioo (a + δ) (b - δ) := ⟨by dsimp [x₁]; linarith, by
        dsimp [x₁, δ]; linarith⟩
      have hx₂_mem : x₂ ∈ Set.Ioo (a + δ) (b - δ) := by
        have hs1 : 0 < step := lt_min (by linarith) (by positivity)
        have hs2 : step ≤ δ / 4 := min_le_left _ _
        exact ⟨by dsimp [x₂, x₁, δ] at hs2 ⊢; linarith, by dsimp [x₂, x₁, δ] at hs2 ⊢; linarith⟩
      by_cases h1 : 1 + s * Real.cos (Real.pi * (k : ℝ) * x₁) = 0
      · refine ⟨x₂, hx₂_mem, ?_⟩
        intro h2
        have hc1 : Real.cos (Real.pi * (k : ℝ) * x₁) = -s := by
          rcases hs with rfl | rfl <;> linarith
        have hc2 : Real.cos (Real.pi * (k : ℝ) * x₂) = -s := by
          rcases hs with rfl | rfl <;> linarith
        have hsin1 : Real.sin (Real.pi * (k : ℝ) * x₁) = 0 := by
          have := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) * x₁)
          rw [hc1] at this
          rcases hs with rfl | rfl <;> nlinarith
        have hsin2 : Real.sin (Real.pi * (k : ℝ) * x₂) = 0 := by
          have := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) * x₂)
          rw [hc2] at this
          rcases hs with rfl | rfl <;> nlinarith
        rw [Real.sin_eq_zero_iff] at hsin1 hsin2
        obtain ⟨m₁, hm₁⟩ := hsin1
        obtain ⟨m₂, hm₂⟩ := hsin2
        have hk_step : ((m₂ - m₁ : ℤ) : ℝ) = (k : ℝ) * step := by
          apply mul_right_cancel₀ Real.pi_ne_zero
          have hx2 : x₂ = x₁ + step := rfl
          push_cast; linarith
        have hpos : 0 < (k : ℝ) * step := mul_pos (by positivity) (lt_min (by linarith) (by positivity))
        have hle : (k : ℝ) * step ≤ 1 / 2 := by
          calc (k : ℝ) * step ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = 1 / 2 := by field_simp
        have hint_pos : 0 < m₂ - m₁ := by exact_mod_cast (hk_step.symm ▸ hpos)
        have hint_le : (1 : ℝ) ≤ ((m₂ - m₁ : ℤ) : ℝ) := by exact_mod_cast hint_pos
        linarith
      · exact ⟨x₁, hx₁_mem, h1⟩
    obtain ⟨x₀, hx₀, hne0⟩ := hex
    have hval_pos : 0 < bump1D a b x₀ * (1 + s * Real.cos (Real.pi * (k : ℝ) * x₀)) := by
      have hx₀1 : a + δ ≤ x₀ := hx₀.1.le
      have hx₀2 : x₀ ≤ b - δ := hx₀.2.le
      dsimp [δ] at hx₀1 hx₀2
      rw [bump1D_eq_one_on hab ⟨hx₀1, hx₀2⟩, one_mul]
      exact lt_of_le_of_ne (by
        have hc := Real.neg_one_le_cos (Real.pi * (k : ℝ) * x₀)
        have hc' := Real.cos_le_one (Real.pi * (k : ℝ) * x₀)
        rcases hs with rfl | rfl <;> linarith) hne0.symm
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_pos_iff_support_of_nonneg hnonneg
      ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)).mpr
        (by
          have hopen : IsOpen ((Function.support (fun x =>
              bump1D a b x * (1 + s * Real.cos (Real.pi * (k : ℝ) * x)))) ∩ Set.Ioo (0 : ℝ) 1) :=
            (hcont.isOpen_support).inter isOpen_Ioo
          have hne : ((Function.support (fun x =>
              bump1D a b x * (1 + s * Real.cos (Real.pi * (k : ℝ) * x)))) ∩ Set.Ioo (0 : ℝ) 1).Nonempty :=
            ⟨x₀, ne_of_gt hval_pos, ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩⟩
          have hpos_m : 0 < volume (Function.support (fun x =>
              bump1D a b x * (1 + s * Real.cos (Real.pi * (k : ℝ) * x))) ∩ Set.Ioo (0 : ℝ) 1) :=
            hopen.measure_pos volume hne
          rw [Measure.restrict_apply' measurableSet_Ioc]
          exact lt_of_lt_of_le hpos_m
            (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self)))
  have hp1 := hp_pos 1 (Or.inl rfl)
  have hm1 := hp_pos (-1) (Or.inr rfl)
  have hi_b : IntervalIntegrable (bump1D a b) volume 0 1 :=
    Continuous.intervalIntegrable (bump1D_contDiff a b).continuous 0 1
  have hi_c : IntervalIntegrable (fun x => bump1D a b x * Real.cos (Real.pi * (k : ℝ) * x))
      volume 0 1 :=
    Continuous.intervalIntegrable ((bump1D_contDiff a b).continuous.mul (by fun_prop)) 0 1
  have hsub1 : (∫ x in (0 : ℝ)..1, bump1D a b x * (1 + 1 * Real.cos (Real.pi * (k : ℝ) * x))) =
      (∫ x in (0 : ℝ)..1, bump1D a b x) +
        ∫ x in (0 : ℝ)..1, bump1D a b x * Real.cos (Real.pi * (k : ℝ) * x) := by
    rw [← intervalIntegral.integral_add hi_b hi_c]
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hsub2 : (∫ x in (0 : ℝ)..1, bump1D a b x * (1 + (-1) * Real.cos (Real.pi * (k : ℝ) * x))) =
      (∫ x in (0 : ℝ)..1, bump1D a b x) -
        ∫ x in (0 : ℝ)..1, bump1D a b x * Real.cos (Real.pi * (k : ℝ) * x) := by
    rw [← intervalIntegral.integral_sub hi_b hi_c]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hsub1] at hp1
  rw [hsub2] at hm1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma A1D_pos_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ m : ℕ+, c₁ ≤ A1D (bump1D a b) m m := by
  let φ := bump1D a b
  have hφ := bump1D_contDiff a b
  have h0 := bump1D_derivs_zero_at_endpoints ha hab hb
  have hI0 := bump1D_integral_pos ha hab hb
  let C2 : ℝ := ∫ x in (0 : ℝ)..1, |deriv (deriv φ) x|
  have hibp : ∀ m : ℕ+, |∫ x in (0 : ℝ)..1, φ x * Real.cos (2 * Real.pi * (m : ℝ) * x)| ≤
      C2 / (2 * Real.pi * (m : ℝ)) ^ 2 := by
    intro m
    have heq : (∫ x in (0 : ℝ)..1, φ x * Real.cos (2 * Real.pi * (m : ℝ) * x)) =
        ∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (2 * (m : ℝ)) * x) := by
      refine intervalIntegral.integral_congr fun x _ => by ring_nf
    rw [heq, intervalIntegral_bump_cos_ibp2 hφ ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
      (2 * (m : ℝ)) (by positivity), abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 1 / (Real.pi * (2 * (m : ℝ))) ^ 2)]
    have hnorm : |∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * (2 * (m : ℝ)) * x)| ≤ C2 := by
      calc |∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * (2 * (m : ℝ)) * x)|
          ≤ ∫ x in (0 : ℝ)..1, |deriv (deriv φ) x * Real.cos (Real.pi * (2 * (m : ℝ)) * x)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ x in (0 : ℝ)..1, |deriv (deriv φ) x| := by
            refine intervalIntegral.integral_mono_ae zero_le_one ?_ ?_ (ae_of_all _ fun x => ?_)
            · exact Continuous.intervalIntegrable
                (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous.mul
                  (by fun_prop)).abs) 0 1
            · exact Continuous.intervalIntegrable
                ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous.abs) 0 1
            · dsimp only
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    calc (1 / (Real.pi * (2 * (m : ℝ))) ^ 2) *
          |∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * (2 * (m : ℝ)) * x)|
        ≤ (1 / (Real.pi * (2 * (m : ℝ))) ^ 2) * C2 :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = C2 / (2 * Real.pi * (m : ℝ)) ^ 2 := by ring
  let I0 := ∫ x in (0 : ℝ)..1, φ x
  have hI0' : 0 < I0 := hI0
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, 1 ≤ M₁ ∧ C2 / (2 * Real.pi * (M₁ : ℝ)) ^ 2 ≤ I0 / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (max C2 0 / (2 * Real.pi ^ 2 * I0)))
    refine ⟨max 1 N, le_max_left 1 N, ?_⟩
    have hM_pos : (0 : ℝ) < (max 1 N : ℕ) := by positivity
    have hsq : max C2 0 / (2 * Real.pi ^ 2 * I0) < ((max 1 N : ℕ) : ℝ) ^ 2 := by
      have h1 : Real.sqrt (max C2 0 / (2 * Real.pi ^ 2 * I0)) < ((max 1 N : ℕ) : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
      have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (max C2 0 / (2 * Real.pi ^ 2 * I0))]) h1
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hC2_le : C2 ≤ ((max 1 N : ℕ) : ℝ) ^ 2 * (2 * Real.pi ^ 2 * I0) := by
      have hle : C2 / (2 * Real.pi ^ 2 * I0) ≤ max C2 0 / (2 * Real.pi ^ 2 * I0) :=
        div_le_div_of_nonneg_right (le_max_left C2 0) (by positivity)
      exact (div_le_iff₀ (by positivity)).mp (le_trans hle hsq.le)
    rw [div_le_iff₀ (by positivity)]
    linarith [show ((max 1 N : ℕ) : ℝ) ^ 2 * (2 * Real.pi ^ 2 * I0) =
      (I0 / 2) * (2 * Real.pi * ((max 1 N : ℕ) : ℝ)) ^ 2 by ring]
  have hA_eq : ∀ m : ℕ+, A1D φ m m =
      I0 - ∫ x in (0 : ℝ)..1, φ x * Real.cos (2 * Real.pi * (m : ℝ) * x) := by
    intro m
    simp only [A1D]
    have hfun : (fun x : ℝ => 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) *
        Real.sin (Real.pi * (m : ℝ) * x))) =
        fun x : ℝ => φ x - φ x * Real.cos (2 * Real.pi * (m : ℝ) * x) := by
      ext x
      have h := Real.cos_two_mul (Real.pi * (m : ℝ) * x)
      have hs := Real.sin_sq_add_cos_sq (Real.pi * (m : ℝ) * x)
      have hsin2 : 2 * Real.sin (Real.pi * (m : ℝ) * x) ^ 2 =
          1 - Real.cos (2 * Real.pi * (m : ℝ) * x) := by
        rw [show 2 * Real.pi * (m : ℝ) * x = 2 * (Real.pi * (m : ℝ) * x) by ring, h]
        linarith
      calc 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m : ℝ) * x))
          = φ x * (2 * Real.sin (Real.pi * (m : ℝ) * x) ^ 2) := by ring
        _ = φ x * (1 - Real.cos (2 * Real.pi * (m : ℝ) * x)) := by rw [hsin2]
        _ = φ x - φ x * Real.cos (2 * Real.pi * (m : ℝ) * x) := by ring
    rw [← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable φ volume 0 1 := Continuous.intervalIntegrable hφ.continuous 0 1
    have hi2 : IntervalIntegrable (fun x => φ x * Real.cos (2 * Real.pi * (m : ℝ) * x)) volume 0 1 :=
      Continuous.intervalIntegrable (hφ.continuous.mul (by fun_prop)) 0 1
    rw [hfun, intervalIntegral.integral_sub hi1 hi2]
  have hpos_each : ∀ m : ℕ+, 0 < A1D φ m m := by
    intro m
    simp only [A1D]
    have hfun : (fun x : ℝ => φ x * Real.sin (Real.pi * (m : ℝ) * x) *
        Real.sin (Real.pi * (m : ℝ) * x)) =
        fun x : ℝ => φ x * Real.sin (Real.pi * (m : ℝ) * x) ^ 2 := by
      ext x; ring
    rw [hfun]
    exact mul_pos two_pos (bump1D_sin_pos_on_subinterval ha hab hb m)
  let S_small := ((Finset.Icc 1 M₁).attach).image
    (fun ⟨k, hk⟩ => (⟨k, (Finset.mem_Icc.mp hk).1⟩ : ℕ+))
  have hS_ne : S_small.Nonempty :=
    ⟨⟨1, Nat.one_pos⟩, Finset.mem_image.mpr ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM₁.1⟩⟩,
      Finset.mem_attach _ _, rfl⟩⟩
  let c_small := S_small.inf' hS_ne (fun m => A1D φ m m)
  have hc_small_pos : 0 < c_small := (Finset.lt_inf'_iff hS_ne).mpr fun m _ => hpos_each m
  refine ⟨min (I0 / 2) c_small, lt_min (by linarith [hI0']) hc_small_pos, fun m => ?_⟩
  by_cases hm : (m : ℕ) ≤ M₁
  · have hmem : m ∈ S_small := Finset.mem_image.mpr
      ⟨⟨m, Finset.mem_Icc.mpr ⟨m.pos, hm⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    exact le_trans (min_le_right _ _) (Finset.inf'_le (fun k => A1D φ k k) hmem)
  · have hm_ge : M₁ ≤ (m : ℕ) := le_of_not_ge hm
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁.1
    have hC2 : 0 ≤ C2 := intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    have hbd : C2 / (2 * Real.pi * (m : ℝ)) ^ 2 ≤ C2 / (2 * Real.pi * (M₁ : ℝ)) ^ 2 := by
      refine div_le_div_of_nonneg_left hC2 (by positivity) ?_
      have hle : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      gcongr
    have hcos_le := le_trans (le_abs_self _) (le_trans (hibp m) (le_trans hbd hM₁.2))
    rw [hA_eq m]
    exact le_trans (min_le_left _ _) (by linarith)

private lemma A1D_decay {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ m m' : ℕ+,
      |A1D (bump1D a b) m m'| ≤ K₁ / ((1 + |(m : ℝ) - (m' : ℝ)|) ^ 3) := by
  let φ := bump1D a b
  have hφ := bump1D_contDiff a b
  have h0 := bump1D_derivs_zero_at_endpoints ha hab hb
  let C0 : ℝ := ∫ x in (0 : ℝ)..1, |φ x|
  let C3 : ℝ := ∫ x in (0 : ℝ)..1, |deriv (deriv (deriv φ)) x|
  let B : ℝ := max 1 (max C0 (8 * C3 / Real.pi ^ 3))
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hcos_k : ∀ k : ℤ,
      |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (k : ℝ) * x)| ≤
        B / ((1 + |(k : ℝ)|) ^ 3) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, abs_zero, add_zero,
        one_pow, div_one]
      calc |∫ x in (0 : ℝ)..1, φ x| ≤ ∫ x in (0 : ℝ)..1, |φ x| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ = C0 := rfl
        _ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have h1k : 1 ≤ |(k : ℝ)| := by
        exact_mod_cast Int.one_le_abs hk
      rw [intervalIntegral_bump_cos_ibp3 hφ h0 (k : ℝ) hkR, abs_mul]
      have hnorm : |∫ x in (0 : ℝ)..1, deriv (deriv (deriv φ)) x * Real.sin (Real.pi * (k : ℝ) * x)| ≤ C3 := by
        have hφ2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
        have hφ3 := (contDiff_infty_iff_deriv.mp hφ2).2
        calc |∫ x in (0 : ℝ)..1, deriv (deriv (deriv φ)) x * Real.sin (Real.pi * (k : ℝ) * x)|
            ≤ ∫ x in (0 : ℝ)..1, |deriv (deriv (deriv φ)) x * Real.sin (Real.pi * (k : ℝ) * x)| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ x in (0 : ℝ)..1, |deriv (deriv (deriv φ)) x| := by
              refine intervalIntegral.integral_mono_ae zero_le_one
                (Continuous.intervalIntegrable (hφ3.continuous.mul (by fun_prop)).abs 0 1)
                (Continuous.intervalIntegrable hφ3.continuous.abs 0 1)
                (ae_of_all _ fun x => ?_)
              dsimp only
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have hpow : (1 + |(k : ℝ)|) ^ 3 ≤ 8 * |(k : ℝ)| ^ 3 := by
        have : 1 + |(k : ℝ)| ≤ 2 * |(k : ℝ)| := by linarith
        nlinarith [sq_nonneg (|(k : ℝ)|)]
      have hC3_nn : 0 ≤ C3 := intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _
      have habs_eq : |1 / (Real.pi * (k : ℝ)) ^ 3| = 1 / (Real.pi * |(k : ℝ)|) ^ 3 := by
        rw [abs_div, abs_one, abs_pow, abs_mul, abs_of_pos Real.pi_pos]
      rw [habs_eq]
      have hB_ge_C3 : 8 * C3 / Real.pi ^ 3 ≤ B :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc (1 / (Real.pi * |(k : ℝ)|) ^ 3) *
            |∫ x in (0 : ℝ)..1, deriv (deriv (deriv φ)) x * Real.sin (Real.pi * (k : ℝ) * x)|
          ≤ (1 / (Real.pi * |(k : ℝ)|) ^ 3) * C3 :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (8 * C3 / Real.pi ^ 3) / (8 * |(k : ℝ)| ^ 3) := by ring
        _ ≤ B / (8 * |(k : ℝ)| ^ 3) :=
            div_le_div_of_nonneg_right hB_ge_C3 (by positivity)
        _ ≤ B / (1 + |(k : ℝ)|) ^ 3 :=
            div_le_div_of_nonneg_left hB_pos.le (by positivity) hpow
  refine ⟨2 * B, by positivity, fun m m' => ?_⟩
  have htrig : (fun x : ℝ => 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) *
      Real.sin (Real.pi * (m' : ℝ) * x))) =
      fun x : ℝ => φ x * Real.cos (Real.pi * ((m : ℤ) - (m' : ℤ) : ℤ) * x) -
        φ x * Real.cos (Real.pi * ((m : ℤ) + (m' : ℤ) : ℤ) * x) := by
    ext x
    have h1 := Real.cos_sub (Real.pi * (m : ℝ) * x) (Real.pi * (m' : ℝ) * x)
    have h2 := Real.cos_add (Real.pi * (m : ℝ) * x) (Real.pi * (m' : ℝ) * x)
    have he1 : Real.pi * (m : ℝ) * x - Real.pi * (m' : ℝ) * x =
        Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x := by push_cast; ring
    have he2 : Real.pi * (m : ℝ) * x + Real.pi * (m' : ℝ) * x =
        Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x := by push_cast; ring
    rw [he1] at h1
    rw [he2] at h2
    have hdiff : 2 * (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)) =
        Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x) -
          Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x) := by
      linarith
    calc 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x))
        = φ x * (2 * (Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x))) := by ring
      _ = φ x * (Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x) -
            Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x)) := by rw [hdiff]
      _ = φ x * Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x) -
            φ x * Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x) := by ring
  have hi_sub : IntervalIntegrable
      (fun x => φ x * Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x)) volume 0 1 :=
    Continuous.intervalIntegrable (hφ.continuous.mul (by fun_prop)) 0 1
  have hi_add : IntervalIntegrable
      (fun x => φ x * Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x)) volume 0 1 :=
    Continuous.intervalIntegrable (hφ.continuous.mul (by fun_prop)) 0 1
  have hA_eq : A1D φ m m' =
      (∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x)) -
        ∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x) := by
    simp only [A1D]
    rw [← intervalIntegral.integral_const_mul, htrig, intervalIntegral.integral_sub hi_sub hi_add]
  rw [hA_eq]
  have h1 := hcos_k ((m : ℤ) - (m' : ℤ))
  have h2 := hcos_k ((m : ℤ) + (m' : ℤ))
  have hle_abs : |(((m : ℤ) - (m' : ℤ) : ℤ) : ℝ)| ≤ |(((m : ℤ) + (m' : ℤ) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_le]
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm'_pos : (0 : ℝ) < m' := by positivity
    rw [abs_of_pos (by linarith)]
    constructor <;> linarith
  have h2' : |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x)| ≤
      B / (1 + |(m : ℝ) - (m' : ℝ)|) ^ 3 := by
    refine le_trans h2 ?_
    refine div_le_div_of_nonneg_left hB_pos.le (by positivity) ?_
    have hp : 1 + |(m : ℝ) - (m' : ℝ)| ≤ 1 + |(((m : ℤ) + (m' : ℤ) : ℤ) : ℝ)| := by
      have : |(((m : ℤ) - (m' : ℤ) : ℤ) : ℝ)| = |(m : ℝ) - (m' : ℝ)| := by push_cast; rfl
      linarith
    have hnn : 0 ≤ 1 + |(m : ℝ) - (m' : ℝ)| := by positivity
    exact pow_le_pow_left₀ hnn hp 3
  have h1' : |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x)| ≤
      B / (1 + |(m : ℝ) - (m' : ℝ)|) ^ 3 := by
    simpa using h1
  calc |(∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x)) -
        ∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x)|
      ≤ |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) * x)| +
        |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (((m : ℤ) + (m' : ℤ) : ℤ) : ℝ) * x)| :=
          abs_sub _ _
    _ ≤ B / (1 + |(m : ℝ) - (m' : ℝ)|) ^ 3 + B / (1 + |(m : ℝ) - (m' : ℝ)|) ^ 3 :=
          add_le_add h1' h2'
    _ = 2 * B / (1 + |(m : ℝ) - (m' : ℝ)|) ^ 3 := by ring

private lemma A1D_cauchySchwarz {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (m m' : ℕ+) :
    A1D φ m m' ^ 2 ≤ A1D φ m m * A1D φ m' m' := by
  have hquad : ∀ t s : ℝ,
      0 ≤ A1D φ m m * t ^ 2 + 2 * A1D φ m m' * t * s + A1D φ m' m' * s ^ 2 := by
    intro t s
    have hint : 0 ≤ 2 * ∫ x in (0 : ℝ)..1,
        φ x * (t * Real.sin (Real.pi * (m : ℝ) * x) + s * Real.sin (Real.pi * (m' : ℝ) * x)) ^ 2 := by
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun x _ => ?_)
      exact mul_nonneg (hφ_nn x) (sq_nonneg _)
    have hexp : (2 * ∫ x in (0 : ℝ)..1,
        φ x * (t * Real.sin (Real.pi * (m : ℝ) * x) + s * Real.sin (Real.pi * (m' : ℝ) * x)) ^ 2) =
        A1D φ m m * t ^ 2 + 2 * A1D φ m m' * t * s + A1D φ m' m' * s ^ 2 := by
      have hi1 : IntervalIntegrable
          (fun x => t ^ 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m : ℝ) * x)))
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hi2 : IntervalIntegrable
          (fun x => (2 * t * s) * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)))
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hi3 : IntervalIntegrable
          (fun x => s ^ 2 * (φ x * Real.sin (Real.pi * (m' : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)))
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hring : (fun x => φ x * (t * Real.sin (Real.pi * (m : ℝ) * x) +
          s * Real.sin (Real.pi * (m' : ℝ) * x)) ^ 2) =
          fun x => (t ^ 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m : ℝ) * x)) +
            (2 * t * s) * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x))) +
            s ^ 2 * (φ x * Real.sin (Real.pi * (m' : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)) := by
        ext x; ring
      rw [hring, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
      simp only [intervalIntegral.integral_const_mul, A1D]
      ring
    linarith
  have hq := hquad (A1D φ m' m') (-A1D φ m m')
  by_cases h0 : A1D φ m' m' = 0
  · have hlin : ∀ t : ℝ, 0 ≤ A1D φ m m * t ^ 2 + 2 * A1D φ m m' * t * 1 := by
      intro t; simpa [h0] using hquad t 1
    have hzero : A1D φ m m' = 0 := by
      by_contra hne
      have ht := hlin (-(A1D φ m m * 0 + 1) * (2 * A1D φ m m')⁻¹)
      have := hquad (-(A1D φ m m + 1) / (2 * A1D φ m m')) (0)
      have hlim := hlin (-(A1D φ m m' / (A1D φ m m + 1)))
      have hlin2 : ∀ t : ℝ, 0 ≤ (A1D φ m m + 1) * t ^ 2 + 2 * A1D φ m m' * t := by
        intro t
        have := hlin t
        nlinarith [sq_nonneg t]
      have hneg := hlin2 (-A1D φ m m' / (A1D φ m m + 1))
      have ha_nn : 0 ≤ A1D φ m m := by simpa using hquad 1 0
      have hdenom : 0 < A1D φ m m + 1 := by linarith
      have hcalc : (A1D φ m m + 1) * (-A1D φ m m' / (A1D φ m m + 1)) ^ 2 +
          2 * A1D φ m m' * (-A1D φ m m' / (A1D φ m m + 1)) =
          -(A1D φ m m' ^ 2) / (A1D φ m m + 1) := by field_simp; ring
      rw [hcalc] at hneg
      have := mul_nonneg hneg hdenom.le
      rw [div_mul_cancel₀ _ hdenom.ne'] at this
      nlinarith [sq_pos_of_ne_zero hne]
    simp [hzero, h0]
  · have hpos : 0 < A1D φ m' m' :=
      lt_of_le_of_ne (by simpa using hquad 0 1) (Ne.symm h0)
    nlinarith

private lemma A1D_strict_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (M₀ : ℕ) :
    ∃ ρ₁ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < 1 ∧
      ∀ m m' : ℕ+, m ≠ m' → Int.natAbs ((m : ℤ) - (m' : ℤ)) < M₀ →
        A1D (bump1D a b) m m' ^ 2 ≤ ρ₁ * (A1D (bump1D a b) m m * A1D (bump1D a b) m' m') := by
  obtain ⟨φ, hφ_eq⟩ : ∃ φ : ℝ → ℝ, φ = bump1D a b := ⟨bump1D a b, rfl⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hφ_eq ▸ bump1D_contDiff a b
  have h0 : φ 0 = 0 ∧ φ 1 = 0 ∧ deriv φ 0 = 0 ∧ deriv φ 1 = 0 ∧
      deriv (deriv φ) 0 = 0 ∧ deriv (deriv φ) 1 = 0 :=
    hφ_eq ▸ bump1D_derivs_zero_at_endpoints ha hab hb
  obtain ⟨I0, hI0_eq⟩ : ∃ I0 : ℝ, I0 = ∫ x in (0 : ℝ)..1, φ x := ⟨_, rfl⟩
  have hI0 : 0 < I0 := by rw [hI0_eq, hφ_eq]; exact bump1D_integral_pos ha hab hb
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => hφ_eq ▸ bump1D_nonneg a b x
  have hpair_lt : ∀ m m' : ℕ+, m ≠ m' →
      A1D φ m m' ^ 2 < A1D φ m m * A1D φ m' m' := by
    intro m m' hmm'
    refine lt_of_le_of_ne (A1D_cauchySchwarz hφ.continuous hφ_nn m m') ?_
    intro heq
    let t := A1D φ m' m'
    let s := -A1D φ m m'
    have hq_zero : 2 * ∫ x in (0 : ℝ)..1,
        φ x * (t * Real.sin (Real.pi * (m : ℝ) * x) + s * Real.sin (Real.pi * (m' : ℝ) * x)) ^ 2 = 0 := by
      have hi1 : IntervalIntegrable
          (fun x => t ^ 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m : ℝ) * x)))
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hi2 : IntervalIntegrable
          (fun x => (2 * t * s) * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)))
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hi3 : IntervalIntegrable
          (fun x => s ^ 2 * (φ x * Real.sin (Real.pi * (m' : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)))
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hring : (fun x => φ x * (t * Real.sin (Real.pi * (m : ℝ) * x) +
          s * Real.sin (Real.pi * (m' : ℝ) * x)) ^ 2) =
          fun x => (t ^ 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m : ℝ) * x)) +
            (2 * t * s) * (φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x))) +
            s ^ 2 * (φ x * Real.sin (Real.pi * (m' : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)) := by
        ext x; ring
      rw [hring, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
      simp only [intervalIntegral.integral_const_mul]
      have hA1 : 2 * ∫ x in (0 : ℝ)..1, φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m : ℝ) * x) = A1D φ m m := rfl
      have hA12 : 2 * ∫ x in (0 : ℝ)..1, φ x * Real.sin (Real.pi * (m : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x) = A1D φ m m' := rfl
      have hA2 : 2 * ∫ x in (0 : ℝ)..1, φ x * Real.sin (Real.pi * (m' : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x) = A1D φ m' m' := rfl
      linear_combination (2 * (t ^ 2 / 2)) * hA1 + (2 * (2 * t * s / 2)) * hA12 + (2 * (s ^ 2 / 2)) * hA2 + A1D φ m' m' * heq.symm
    have hint_zero : (∫ x in (0 : ℝ)..1,
        φ x * (t * Real.sin (Real.pi * (m : ℝ) * x) + s * Real.sin (Real.pi * (m' : ℝ) * x)) ^ 2) = 0 := by
      linarith
    let δ := (b - a) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let g : ℝ → ℝ := fun x =>
      t * Real.sin (Real.pi * (m : ℝ) * x) + s * Real.sin (Real.pi * (m' : ℝ) * x)
    have hg_zero : ∀ x ∈ Set.Ioo (a + δ) (b - δ), g x = 0 := by
      intro x hx
      by_contra hx0
      let F : ℝ → ℝ := fun y => φ y * (g y) ^ 2
      have hF_cont : Continuous F := hφ.continuous.mul (by fun_prop)
      have hF_nn : ∀ y, 0 ≤ F y := fun y => mul_nonneg (hφ_nn y) (sq_nonneg _)
      have hx_pos : 0 < F x := by
        have hx1 : a + δ ≤ x := hx.1.le
        have hx2 : x ≤ b - δ := hx.2.le
        dsimp [δ] at hx1 hx2
        dsimp [F]; rw [hφ_eq]
        rw [bump1D_eq_one_on hab ⟨hx1, hx2⟩, one_mul]
        exact sq_pos_of_ne_zero hx0
      have hpos_int : 0 < ∫ y in (0 : ℝ)..1, F y := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine (integral_pos_iff_support_of_nonneg hF_nn
          ((hF_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)).mpr ?_
        have hopen : IsOpen (Function.support F ∩ Set.Ioo (0 : ℝ) 1) :=
          (hF_cont.isOpen_support).inter isOpen_Ioo
        have hne : (Function.support F ∩ Set.Ioo (0 : ℝ) 1).Nonempty :=
          ⟨x, ne_of_gt hx_pos, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
        rw [Measure.restrict_apply' measurableSet_Ioc]
        exact lt_of_lt_of_le (hopen.measure_pos volume hne)
          (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
      linarith
    have hg_dd : ∀ x, HasDerivAt (fun y => deriv g y)
        (-Real.pi ^ 2 * ((m : ℝ) ^ 2 * t * Real.sin (Real.pi * (m : ℝ) * x) +
          (m' : ℝ) ^ 2 * s * Real.sin (Real.pi * (m' : ℝ) * x))) x := by
      intro x
      have hd1 : ∀ y, HasDerivAt g
          (t * (Real.pi * (m : ℝ)) * Real.cos (Real.pi * (m : ℝ) * y) +
            s * (Real.pi * (m' : ℝ)) * Real.cos (Real.pi * (m' : ℝ) * y)) y := by
        intro y
        have hsm : HasDerivAt (fun z => Real.sin (Real.pi * (m : ℝ) * z))
            (Real.cos (Real.pi * (m : ℝ) * y) * (Real.pi * (m : ℝ))) y := by
          simpa only [mul_one, Function.comp_def] using
            (Real.hasDerivAt_sin (Real.pi * (m : ℝ) * y)).comp y
              ((hasDerivAt_id y).const_mul (Real.pi * (m : ℝ)))
        have hsm' : HasDerivAt (fun z => Real.sin (Real.pi * (m' : ℝ) * z))
            (Real.cos (Real.pi * (m' : ℝ) * y) * (Real.pi * (m' : ℝ))) y := by
          simpa only [mul_one, Function.comp_def] using
            (Real.hasDerivAt_sin (Real.pi * (m' : ℝ) * y)).comp y
              ((hasDerivAt_id y).const_mul (Real.pi * (m' : ℝ)))
        exact ((hsm.const_mul t).add (hsm'.const_mul s)).congr_deriv (by ring)
      have hderiv_eq : (fun y => deriv g y) = fun y =>
          t * (Real.pi * (m : ℝ)) * Real.cos (Real.pi * (m : ℝ) * y) +
            s * (Real.pi * (m' : ℝ)) * Real.cos (Real.pi * (m' : ℝ) * y) :=
        funext fun y => (hd1 y).deriv
      rw [hderiv_eq]
      have hcm : HasDerivAt (fun z => Real.cos (Real.pi * (m : ℝ) * z))
          (-Real.sin (Real.pi * (m : ℝ) * x) * (Real.pi * (m : ℝ))) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_cos (Real.pi * (m : ℝ) * x)).comp x
            ((hasDerivAt_id x).const_mul (Real.pi * (m : ℝ)))
      have hcm' : HasDerivAt (fun z => Real.cos (Real.pi * (m' : ℝ) * z))
          (-Real.sin (Real.pi * (m' : ℝ) * x) * (Real.pi * (m' : ℝ))) x := by
        simpa only [mul_one, Function.comp_def] using
          (Real.hasDerivAt_cos (Real.pi * (m' : ℝ) * x)).comp x
            ((hasDerivAt_id x).const_mul (Real.pi * (m' : ℝ)))
      exact ((hcm.const_mul (t * (Real.pi * (m : ℝ)))).add
        (hcm'.const_mul (s * (Real.pi * (m' : ℝ))))).congr_deriv (by ring)
    have hkill : ∀ x ∈ Set.Ioo (a + δ) (b - δ),
        ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) * t * Real.sin (Real.pi * (m : ℝ) * x) = 0 := by
      intro x hx
      have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hg_zero y hy
      have hd_ev : deriv g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        rw [hy.deriv_eq]
        simp
      have hdd0 : deriv (deriv g) x = 0 := by
        rw [hd_ev.deriv_eq]
        simp
      have hdd_val := (hg_dd x).deriv
      rw [hdd0] at hdd_val
      have hpi0 : (-Real.pi ^ 2 : ℝ) ≠ 0 := by
        intro h
        exact Real.pi_ne_zero (by nlinarith)
      have hsum2 : (m : ℝ) ^ 2 * t * Real.sin (Real.pi * (m : ℝ) * x) +
          (m' : ℝ) ^ 2 * s * Real.sin (Real.pi * (m' : ℝ) * x) = 0 :=
        (mul_eq_zero.mp hdd_val.symm).resolve_left hpi0
      have hsum1 := hg_zero x hx
      dsimp [g] at hsum1
      linear_combination hsum2 - (m' : ℝ) ^ 2 * hsum1
    have hmn_ne : (m : ℝ) ^ 2 - (m' : ℝ) ^ 2 ≠ 0 := by
      intro h
      have hsq : (m : ℝ) ^ 2 = (m' : ℝ) ^ 2 := sub_eq_zero.mp h
      have hpos_m : (0 : ℝ) ≤ m := by positivity
      have hpos_m' : (0 : ℝ) ≤ m' := by positivity
      have heq_r : (m : ℝ) = (m' : ℝ) := by nlinarith
      exact hmm' (PNat.coe_injective (by exact_mod_cast heq_r))
    have ht_pos : 0 < t := by
      dsimp [t, A1D]
      have hfun : (fun x => φ x * Real.sin (Real.pi * (m' : ℝ) * x) * Real.sin (Real.pi * (m' : ℝ) * x)) =
          fun x => φ x * Real.sin (Real.pi * (m' : ℝ) * x) ^ 2 := by ext x; ring
      rw [hfun, hφ_eq]
      exact mul_pos two_pos (bump1D_sin_pos_on_subinterval ha hab hb m')
    have hsin_zero : ∀ x ∈ Set.Ioo (a + δ) (b - δ), Real.sin (Real.pi * (m : ℝ) * x) = 0 := by
      intro x hx
      have h1 := hkill x hx
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hmn_ne ht_pos.ne')
    have hpos_int : 0 < ∫ x in (0 : ℝ)..1, φ x * Real.sin (Real.pi * (m : ℝ) * x) ^ 2 := by
      rw [hφ_eq]; exact bump1D_sin_pos_on_subinterval ha hab hb m
    let x₁ := a + δ + δ / 4
    let step := min (δ / 4) (1 / (2 * (m : ℝ)))
    let x₂ := x₁ + step
    have hx₁ : x₁ ∈ Set.Ioo (a + δ) (b - δ) := ⟨by dsimp [x₁]; linarith, by dsimp [x₁, δ]; linarith⟩
    have hs1 : 0 < step := lt_min (by linarith) (by positivity)
    have hs2 : step ≤ δ / 4 := min_le_left _ _
    have hx₂ : x₂ ∈ Set.Ioo (a + δ) (b - δ) :=
      ⟨by dsimp [x₂, x₁]; linarith [hs1],
       by have hlt : a + δ + δ / 4 + δ / 4 < b - δ := by dsimp [δ]; linarith
          dsimp [x₂, x₁]; linarith [hs2, hlt]⟩
    have hs1 := hsin_zero x₁ hx₁
    have hs2 := hsin_zero x₂ hx₂
    rw [Real.sin_eq_zero_iff] at hs1 hs2
    obtain ⟨k₁, hk₁⟩ := hs1
    obtain ⟨k₂, hk₂⟩ := hs2
    have hstep : ((k₂ - k₁ : ℤ) : ℝ) = (m : ℝ) * step := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      have hx2 : x₂ = x₁ + step := rfl
      push_cast; linarith
    have hp : 0 < (m : ℝ) * step := mul_pos (by positivity)
      (lt_min (by linarith) (by positivity))
    have hl : (m : ℝ) * step ≤ 1 / 2 :=
      calc (m : ℝ) * step ≤ (m : ℝ) * (1 / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 / 2 := by field_simp
    have hk_pos : 0 < k₂ - k₁ := by exact_mod_cast (hstep.symm ▸ hp)
    have hk_ge : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hk_pos
    linarith
  by_cases hM0 : M₀ ≤ 1
  · refine ⟨0, le_rfl, one_pos, fun m m' hmm' hnat => ?_⟩
    exfalso
    apply hmm'
    exact PNat.coe_injective (by omega)
  · have hM0_ge : 2 ≤ M₀ := by omega
    let Ks := ((Finset.Icc 1 (M₀ - 1)).attach).image
      (fun ⟨k, hk⟩ => (⟨k, (Finset.mem_Icc.mp hk).1⟩ : ℕ+))
    have hKs_ne : Ks.Nonempty :=
      ⟨⟨1, Nat.one_pos⟩, Finset.mem_image.mpr ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩,
        Finset.mem_attach _ _, rfl⟩⟩
    obtain ⟨c_cos, hc_cos_eq⟩ : ∃ x : ℝ, x = Ks.sup' hKs_ne
        (fun k => |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (k : ℝ) * x)|) := ⟨_, rfl⟩
    have hc_cos_lt : c_cos < I0 := by
      rw [hc_cos_eq, Finset.sup'_lt_iff hKs_ne]
      intro k _
      rw [hI0_eq, hφ_eq]
      exact bump1D_cos_strict_lt ha hab hb k
    have hc_cos_nn : 0 ≤ c_cos := by
      obtain ⟨k₀, hk₀⟩ := hKs_ne
      rw [hc_cos_eq]
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (s := Ks)
          (fun k => |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (k : ℝ) * x)|) hk₀)
    obtain ⟨η, hη_eq⟩ : ∃ x : ℝ, x = (I0 - c_cos) / 3 := ⟨_, rfl⟩
    have hη : 0 < η := by rw [hη_eq]; linarith
    obtain ⟨C2, hC2_eq⟩ : ∃ x : ℝ, x = ∫ x in (0 : ℝ)..1, |deriv (deriv φ) x| := ⟨_, rfl⟩
    have hibp : ∀ k : ℕ+, |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (k : ℝ) * x)| ≤
        C2 / (Real.pi * (k : ℝ)) ^ 2 := by
      intro k
      rw [intervalIntegral_bump_cos_ibp2 hφ ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
        (k : ℝ) (by positivity), abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 1 / (Real.pi * (k : ℝ)) ^ 2)]
      have hnorm : |∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * (k : ℝ) * x)| ≤ C2 := by
        rw [hC2_eq]
        calc |∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * (k : ℝ) * x)|
            ≤ ∫ x in (0 : ℝ)..1, |deriv (deriv φ) x * Real.cos (Real.pi * (k : ℝ) * x)| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ x in (0 : ℝ)..1, |deriv (deriv φ) x| := by
              refine intervalIntegral.integral_mono_ae zero_le_one ?_ ?_ (ae_of_all _ fun x => ?_)
              · exact Continuous.intervalIntegrable
                  (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous.mul
                    (by fun_prop)).abs) 0 1
              · exact Continuous.intervalIntegrable
                  ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous.abs) 0 1
              · dsimp only
                rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      calc (1 / (Real.pi * (k : ℝ)) ^ 2) *
            |∫ x in (0 : ℝ)..1, deriv (deriv φ) x * Real.cos (Real.pi * (k : ℝ) * x)|
          ≤ (1 / (Real.pi * (k : ℝ)) ^ 2) * C2 := mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = C2 / (Real.pi * (k : ℝ)) ^ 2 := by ring
    obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, 1 ≤ M₁ ∧ C2 / (Real.pi * (M₁ : ℝ)) ^ 2 ≤ η := by
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (max C2 0 / (Real.pi ^ 2 * η)))
      refine ⟨max 1 N, le_max_left 1 N, ?_⟩
      have hM_pos : (0 : ℝ) < (max 1 N : ℕ) := by positivity
      have hsq : max C2 0 / (Real.pi ^ 2 * η) < ((max 1 N : ℕ) : ℝ) ^ 2 := by
        have h1 : Real.sqrt (max C2 0 / (Real.pi ^ 2 * η)) < ((max 1 N : ℕ) : ℝ) :=
          lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
        have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (max C2 0 / (Real.pi ^ 2 * η))]) h1
        rwa [Real.sq_sqrt (div_nonneg (le_max_right C2 0) (mul_pos (sq_pos_of_pos Real.pi_pos) hη).le)] at h2
      have hC2_le : C2 ≤ ((max 1 N : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 * η) :=
        (div_le_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) hη)).mp
          (le_trans (div_le_div_of_nonneg_right (le_max_left C2 0)
            (mul_pos (sq_pos_of_pos Real.pi_pos) hη).le) hsq.le)
      rw [div_le_iff₀ (pow_pos (mul_pos Real.pi_pos hM_pos) 2)]
      linarith [show ((max 1 N : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 * η) =
        η * (Real.pi * ((max 1 N : ℕ) : ℝ)) ^ 2 by ring]
    obtain ⟨ρ_tail, hρ_tail_eq⟩ : ∃ x : ℝ, x = ((c_cos + η) / (I0 - η)) ^ 2 := ⟨_, rfl⟩
    have hI0_sub_pos : 0 < I0 - η := by rw [hη_eq]; linarith
    have hratio_lt : (c_cos + η) / (I0 - η) < 1 := by
      rw [div_lt_one hI0_sub_pos, hη_eq]
      linarith
    have hρ_tail_lt : ρ_tail < 1 := by
      rw [hρ_tail_eq]
      have hnn : 0 ≤ (c_cos + η) / (I0 - η) := div_nonneg (add_nonneg hc_cos_nn hη.le) hI0_sub_pos.le
      nlinarith
    have hρ_tail_nn : 0 ≤ ρ_tail := by rw [hρ_tail_eq]; exact sq_nonneg _
    let box := ((Finset.Icc 1 (M₁ + M₀)) ×ˢ (Finset.Icc 1 (M₁ + M₀))).filter
      (fun p : ℕ × ℕ => p.1 ≠ p.2)
    let box_p : Finset (ℕ+ × ℕ+) := box.attach.image
      (fun ⟨⟨u, v⟩, huv⟩ =>
        have huv' := (Finset.mem_filter.mp huv).1
        (⟨u, (Finset.mem_Icc.mp (Finset.mem_product.mp huv').1).1⟩,
         ⟨v, (Finset.mem_Icc.mp (Finset.mem_product.mp huv').2).1⟩))
    have hA_pos : ∀ k : ℕ+, 0 < A1D φ k k := by
      intro k
      simp only [A1D]
      have hfun : (fun x => φ x * Real.sin (Real.pi * (k : ℝ) * x) * Real.sin (Real.pi * (k : ℝ) * x)) =
          fun x => φ x * Real.sin (Real.pi * (k : ℝ) * x) ^ 2 := by ext x; ring
      rw [hfun, hφ_eq]
      exact mul_pos two_pos (bump1D_sin_pos_on_subinterval ha hab hb k)
    let ratio : ℕ+ × ℕ+ → ℝ := fun p => A1D φ p.1 p.2 ^ 2 / (A1D φ p.1 p.1 * A1D φ p.2 p.2)
    obtain ⟨ρ_head, hρ_head_eq⟩ :
        ∃ x : ℝ, x = (if h : box_p.Nonempty then box_p.sup' h ratio else 0) := ⟨_, rfl⟩
    have hρ_head_lt : ρ_head < 1 := by
      rw [hρ_head_eq]
      by_cases h : box_p.Nonempty
      · simp only [dif_pos h, Finset.sup'_lt_iff h]
        intro p hp
        have hp_ne : p.1 ≠ p.2 := by
          rw [Finset.mem_image] at hp
          obtain ⟨⟨⟨u, v⟩, huv⟩, _, hp_eq⟩ := hp
          have hne := (Finset.mem_filter.mp huv).2
          intro hpeq
          apply hne
          have hpeq' : (p.1 : ℕ) = (p.2 : ℕ) := congrArg PNat.val hpeq
          have := congrArg (fun q : ℕ+ × ℕ+ => ((q.1 : ℕ), (q.2 : ℕ))) hp_eq
          simp only at this
          have hu : (p.1 : ℕ) = u := (Prod.ext_iff.mp this).1.symm
          have hv : (p.2 : ℕ) = v := (Prod.ext_iff.mp this).2.symm
          omega
        have hpos_prod : 0 < A1D φ p.1 p.1 * A1D φ p.2 p.2 := mul_pos (hA_pos p.1) (hA_pos p.2)
        exact (div_lt_one hpos_prod).mpr (hpair_lt p.1 p.2 hp_ne)
      · simp [dif_neg h]
    have hρ_head_nn : 0 ≤ ρ_head := by
      rw [hρ_head_eq]
      by_cases h : box_p.Nonempty
      · obtain ⟨p₀, hp₀⟩ := id h
        simp only [dif_pos h]
        refine le_trans ?_ (Finset.le_sup' (s := box_p) ratio hp₀)
        dsimp [ratio]
        exact div_nonneg (sq_nonneg _) (mul_pos (hA_pos p₀.1) (hA_pos p₀.2)).le
      · simp [dif_neg h]
    have hmain : ∃ ρ₁ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < 1 ∧
        ∀ m m' : ℕ+, m ≠ m' → Int.natAbs ((m : ℤ) - (m' : ℤ)) < M₀ →
          A1D φ m m' ^ 2 ≤ ρ₁ * (A1D φ m m * A1D φ m' m') := by
      refine ⟨max ρ_tail ρ_head, le_max_of_le_left hρ_tail_nn, max_lt hρ_tail_lt hρ_head_lt,
        fun m m' hmm' hnat => ?_⟩
      by_cases hboth : M₁ ≤ (m : ℕ) ∧ M₁ ≤ (m' : ℕ)
      · have hA_eq : ∀ k : ℕ+, A1D φ k k =
            I0 - ∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (2 * (k : ℝ)) * x) := by
          intro k
          simp only [A1D]
          have hfun : (fun x => 2 * (φ x * Real.sin (Real.pi * (k : ℝ) * x) *
              Real.sin (Real.pi * (k : ℝ) * x))) =
              fun x => φ x - φ x * Real.cos (Real.pi * (2 * (k : ℝ)) * x) := by
            ext x
            have h := Real.cos_two_mul (Real.pi * (k : ℝ) * x)
            have hs := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) * x)
            have hsin2 : 2 * Real.sin (Real.pi * (k : ℝ) * x) ^ 2 =
                1 - Real.cos (Real.pi * (2 * (k : ℝ)) * x) := by
              rw [show Real.pi * (2 * (k : ℝ)) * x = 2 * (Real.pi * (k : ℝ) * x) by ring, h]
              linarith
            calc 2 * (φ x * Real.sin (Real.pi * (k : ℝ) * x) * Real.sin (Real.pi * (k : ℝ) * x))
                = φ x * (2 * Real.sin (Real.pi * (k : ℝ) * x) ^ 2) := by ring
              _ = φ x * (1 - Real.cos (Real.pi * (2 * (k : ℝ)) * x)) := by rw [hsin2]
              _ = φ x - φ x * Real.cos (Real.pi * (2 * (k : ℝ)) * x) := by ring
          have hi1 : IntervalIntegrable φ volume 0 1 :=
            Continuous.intervalIntegrable hφ.continuous 0 1
          have hi2 : IntervalIntegrable (fun x => φ x * Real.cos (Real.pi * (2 * (k : ℝ)) * x))
              volume 0 1 := Continuous.intervalIntegrable (hφ.continuous.mul (by fun_prop)) 0 1
          rw [← intervalIntegral.integral_const_mul, hfun, intervalIntegral.integral_sub hi1 hi2, ← hI0_eq]
        have hC2_nn : 0 ≤ C2 := by
          rw [hC2_eq]
          exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
        have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁.1
        have hdiag_ge : ∀ k : ℕ+, M₁ ≤ (k : ℕ) → I0 - η ≤ A1D φ k k := by
          intro k hk
          let k2 : ℕ+ := ⟨2 * (k : ℕ), by omega⟩
          have hc_le : |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (2 * (k : ℝ)) * x)| ≤ η := by
            have hk2_eq : (k2 : ℝ) = 2 * (k : ℝ) := by dsimp [k2]; push_cast; rfl
            have hk2_ge : (M₁ : ℝ) ≤ (k2 : ℝ) := by
              have : M₁ ≤ 2 * (k : ℕ) := by omega
              exact_mod_cast this
            have hbd : C2 / (Real.pi * (k2 : ℝ)) ^ 2 ≤ C2 / (Real.pi * (M₁ : ℝ)) ^ 2 := by
              refine div_le_div_of_nonneg_left hC2_nn (pow_pos (mul_pos Real.pi_pos hM₁_pos) 2) ?_
              exact pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hM₁_pos.le)
                (mul_le_mul_of_nonneg_left hk2_ge Real.pi_pos.le) 2
            have h1 := le_trans (hibp k2) (le_trans hbd hM₁.2)
            rw [hk2_eq] at h1
            exact h1
          rw [hA_eq k]
          linarith [(abs_le.mp hc_le).2]
        have hAmm := hdiag_ge m hboth.1
        have hAm'm' := hdiag_ge m' hboth.2
        let d_nat : ℕ := Int.natAbs ((m : ℤ) - (m' : ℤ))
        have hd_pos : 1 ≤ d_nat := by
          dsimp [d_nat]
          have hne : (m : ℤ) - (m' : ℤ) ≠ 0 := by
            intro hz; exact hmm' (PNat.coe_injective (by omega))
          exact Int.natAbs_pos.mpr hne
        let kd : ℕ+ := ⟨d_nat, hd_pos⟩
        have hkd_mem : kd ∈ Ks := Finset.mem_image.mpr
          ⟨⟨d_nat, Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hdiff_le : |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * ((m : ℝ) - (m' : ℝ)) * x)| ≤ c_cos := by
          have habs_eq : |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * ((m : ℝ) - (m' : ℝ)) * x)| =
              |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (kd : ℝ) * x)| := by
            by_cases hge : (m' : ℕ) ≤ (m : ℕ)
            · have : (m : ℝ) - (m' : ℝ) = (kd : ℝ) := by
                have : ((m : ℤ) - (m' : ℤ)) = (d_nat : ℤ) := by
                  dsimp [d_nat]; omega
                exact_mod_cast this
              rw [this]
            · have : (m : ℝ) - (m' : ℝ) = -(kd : ℝ) := by
                have : ((m : ℤ) - (m' : ℤ)) = -(d_nat : ℤ) := by
                  dsimp [d_nat]; omega
                exact_mod_cast this
              simp_rw [this, show ∀ x, Real.pi * -(kd : ℝ) * x = -(Real.pi * (kd : ℝ) * x) by intro x; ring,
                Real.cos_neg]
          rw [habs_eq, hc_cos_eq]
          exact Finset.le_sup' (s := Ks) (fun k => |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * (k : ℝ) * x)|) hkd_mem
        let ks : ℕ+ := ⟨(m : ℕ) + (m' : ℕ), by omega⟩
        have hsum_le : |∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * ((m : ℝ) + (m' : ℝ)) * x)| ≤ η := by
          have hks_eq : (ks : ℝ) = (m : ℝ) + (m' : ℝ) := by dsimp [ks]; push_cast; rfl
          have hks_ge : (M₁ : ℝ) ≤ (ks : ℝ) := by
            have : M₁ ≤ (m : ℕ) + (m' : ℕ) := by omega
            exact_mod_cast this
          have hbd : C2 / (Real.pi * (ks : ℝ)) ^ 2 ≤ C2 / (Real.pi * (M₁ : ℝ)) ^ 2 := by
            refine div_le_div_of_nonneg_left hC2_nn (pow_pos (mul_pos Real.pi_pos hM₁_pos) 2) ?_
            exact pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hM₁_pos.le)
              (mul_le_mul_of_nonneg_left hks_ge Real.pi_pos.le) 2
          have h1 := le_trans (hibp ks) (le_trans hbd hM₁.2)
          rw [hks_eq] at h1
          exact h1
        have hA_off_eq : A1D φ m m' =
            (∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * ((m : ℝ) - (m' : ℝ)) * x)) -
              ∫ x in (0 : ℝ)..1, φ x * Real.cos (Real.pi * ((m : ℝ) + (m' : ℝ)) * x) := by
          simp only [A1D]
          have htrig : (fun x => 2 * (φ x * Real.sin (Real.pi * (m : ℝ) * x) *
              Real.sin (Real.pi * (m' : ℝ) * x))) =
              fun x => φ x * Real.cos (Real.pi * ((m : ℝ) - (m' : ℝ)) * x) -
                φ x * Real.cos (Real.pi * ((m : ℝ) + (m' : ℝ)) * x) := by
            ext x
            have h1 := Real.cos_sub (Real.pi * (m : ℝ) * x) (Real.pi * (m' : ℝ) * x)
            have h2 := Real.cos_add (Real.pi * (m : ℝ) * x) (Real.pi * (m' : ℝ) * x)
            rw [show Real.pi * ((m : ℝ) - (m' : ℝ)) * x = Real.pi * (m : ℝ) * x - Real.pi * (m' : ℝ) * x by ring,
                show Real.pi * ((m : ℝ) + (m' : ℝ)) * x = Real.pi * (m : ℝ) * x + Real.pi * (m' : ℝ) * x by ring,
                h1, h2]
            ring
          rw [← intervalIntegral.integral_const_mul, htrig]
          exact intervalIntegral.integral_sub
            (Continuous.intervalIntegrable (hφ.continuous.mul (by fun_prop)) 0 1)
            (Continuous.intervalIntegrable (hφ.continuous.mul (by fun_prop)) 0 1)
        have hA_off_le : |A1D φ m m'| ≤ c_cos + η := by
          rw [hA_off_eq]
          exact le_trans (abs_sub _ _) (add_le_add hdiff_le hsum_le)
        have hsq_off : A1D φ m m' ^ 2 ≤ (c_cos + η) ^ 2 := by
          rw [← sq_abs (A1D φ m m')]
          exact pow_le_pow_left₀ (abs_nonneg _) hA_off_le 2
        have hsq_diag : (I0 - η) ^ 2 ≤ A1D φ m m * A1D φ m' m' := by
          rw [sq]
          exact mul_le_mul hAmm hAm'm' hI0_sub_pos.le (hA_pos m).le
        have hdiv : A1D φ m m' ^ 2 ≤ ρ_tail * (A1D φ m m * A1D φ m' m') := by
          have : ρ_tail = (c_cos + η) ^ 2 / (I0 - η) ^ 2 := by rw [hρ_tail_eq, div_pow]
          rw [this]
          have hpos_d : 0 < (I0 - η) ^ 2 := sq_pos_of_pos hI0_sub_pos
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos_d]
          exact le_trans (mul_le_mul_of_nonneg_right hsq_off hpos_d.le)
            (mul_le_mul_of_nonneg_left hsq_diag (sq_nonneg _))
        exact le_trans hdiv (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_pos (hA_pos m) (hA_pos m')).le)
      · have hlt : (m : ℕ) < M₁ ∨ (m' : ℕ) < M₁ := by
          rw [not_and_or] at hboth
          rcases hboth with h | h
          · left; omega
          · right; omega
        have hm_le : (m : ℕ) ≤ M₁ + M₀ := by omega
        have hm'_le : (m' : ℕ) ≤ M₁ + M₀ := by omega
        have hmem_box : ((m : ℕ), (m' : ℕ)) ∈ box := by
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          refine ⟨⟨⟨m.pos, hm_le⟩, ⟨m'.pos, hm'_le⟩⟩, ?_⟩
          intro h; exact hmm' (PNat.coe_injective h)
        have hmem_p : (m, m') ∈ box_p := Finset.mem_image.mpr
          ⟨⟨((m : ℕ), (m' : ℕ)), hmem_box⟩, Finset.mem_attach _ _, by ext <;> rfl⟩
        have hpos_prod : 0 < A1D φ m m * A1D φ m' m' := mul_pos (hA_pos m) (hA_pos m')
        have hle_sup : ratio (m, m') ≤ ρ_head := by
          have hne : box_p.Nonempty := ⟨(m, m'), hmem_p⟩
          rw [hρ_head_eq]
          simp only [dif_pos hne]
          exact Finset.le_sup' (s := box_p) ratio hmem_p
        have hdiv : A1D φ m m' ^ 2 ≤ ρ_head * (A1D φ m m * A1D φ m' m') :=
          (div_le_iff₀ hpos_prod).mp hle_sup
        exact le_trans hdiv (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos_prod.le)
    rwa [hφ_eq] at hmain

private lemma gram_expand_on_box {a₁ b₁ a₂ b₂ : ℝ} (_ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (_hb₁ : b₁ < 1)
    (_ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (_hb₂ : b₂ < 1)
    {V : Set (ℝ × ℝ)} (hV_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ V)
    (hV_sq : V ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hV_meas : MeasurableSet V)
    (S : Finset (ℕ+ × ℕ+)) (c : ℕ+ × ℕ+ → ℂ) :
    (∑ p ∈ S, ∑ q ∈ S,
        (starRingEnd ℂ (c p) * c q *
          (A1D (bump1D a₁ b₁) p.1 q.1 * A1D (bump1D a₂ b₂) p.2 q.2 : ℂ)).re) ≤
      ∫ p in V, ‖∑ q ∈ S, c q * sineMode q.1 q.2 p‖ ^ 2 := by
  let φ₁ := bump1D a₁ b₁
  let φ₂ := bump1D a₂ b₂
  let Φ : ℝ × ℝ → ℝ := fun p => φ₁ p.1 * φ₂ p.2
  have hΦ_nn : ∀ p, 0 ≤ Φ p := fun p => mul_nonneg (bump1D_nonneg a₁ b₁ p.1) (bump1D_nonneg a₂ b₂ p.2)
  have hΦ_le : ∀ p, Φ p ≤ 1 := fun p => mul_le_one₀ (bump1D_le_one a₁ b₁ p.1)
    (bump1D_nonneg a₂ b₂ p.2) (bump1D_le_one a₂ b₂ p.2)
  have hΦ_cont : Continuous Φ :=
    ((bump1D_contDiff a₁ b₁).continuous.comp continuous_fst).mul
      ((bump1D_contDiff a₂ b₂).continuous.comp continuous_snd)
  let f : ℝ × ℝ → ℂ := fun p => ∑ q ∈ S, c q * sineMode q.1 q.2 p
  have hf_cont : Continuous f := by
    refine continuous_finsetSum _ fun q _ => continuous_const.mul ?_
    unfold sineMode; fun_prop
  have hmono : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, Φ p * ‖f p‖ ^ 2) ≤
      ∫ p in V, ‖f p‖ ^ 2 := by
    have hsplit_eq : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, Φ p * ‖f p‖ ^ 2) =
        ∫ p in V, Φ p * ‖f p‖ ^ 2 := by
      have hi1 : IntegrableOn (fun p => Φ p * ‖f p‖ ^ 2) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
        ((hΦ_cont.continuousOn.mul (hf_cont.norm.pow 2).continuousOn).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      rw [← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        ← MeasureTheory.integral_indicator hV_meas]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hpV : p ∈ V
      · simp [hpV, hV_sq hpV]
      · have hp_not : p ∉ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ := fun h => hpV (hV_sub h)
        have hzero : Φ p = 0 := by
          simp only [Set.mem_prod, not_and_or] at hp_not
          rcases hp_not with h1 | h2
          · simp only [Φ, φ₁, bump1D_eq_zero_of_notMem hab₁ h1, zero_mul]
          · simp only [Φ, φ₂, bump1D_eq_zero_of_notMem hab₂ h2, mul_zero]
        by_cases hsq : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 <;> simp [hpV, hsq, hzero]
    rw [hsplit_eq]
    refine setIntegral_mono_on ?_ ?_ hV_meas fun p _ => ?_
    · exact ((hΦ_cont.continuousOn.mul (hf_cont.norm.pow 2).continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (hV_sq.trans (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
    · exact (((hf_cont.norm.pow 2).continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (hV_sq.trans (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
    · exact mul_le_of_le_one_left (sq_nonneg _) (hΦ_le p)
  refine le_trans ?_ hmono
  have hcont_prod : ContinuousOn (fun p : ℝ × ℝ => Φ p * ‖f p‖ ^ 2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hΦ_cont.mul (hf_cont.norm.pow 2)).continuousOn
  rw [setIntegral_Ioo_prod_eq hcont_prod]
  have hexp_pt : ∀ x y : ℝ,
      Φ (x, y) * ‖f (x, y)‖ ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S,
          ((starRingEnd ℂ (c p) * c q *
            ((4 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x)) *
              (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)) : ℝ) : ℂ)).re) := by
    intro x y
    have hnorm : (‖f (x, y)‖ ^ 2 : ℝ) = (starRingEnd ℂ (f (x, y)) * f (x, y)).re := by
      rw [mul_comm (starRingEnd ℂ (f (x, y))) (f (x, y)), Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm]
    have hsum_conj : starRingEnd ℂ (f (x, y)) =
        ∑ p ∈ S, starRingEnd ℂ (c p) * sineMode p.1 p.2 (x, y) := by
      simp only [f, map_sum, map_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      simp only [sineMode, map_mul, map_ofNat, Complex.conj_ofReal]
    rw [hsum_conj, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.re_ofReal_mul]
    dsimp [f]
    rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    simp only [Φ, sineMode]
    push_cast
    ring
  have hint_xy : ∀ p q : ℕ+ × ℕ+,
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (starRingEnd ℂ (c p) * c q *
          ((4 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x)) *
            (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)) : ℝ) : ℂ)).re) =
      (starRingEnd ℂ (c p) * c q * (A1D φ₁ p.1 q.1 * A1D φ₂ p.2 q.2 : ℂ)).re := by
    intro p q
    have hre : ∀ x y : ℝ,
        (starRingEnd ℂ (c p) * c q *
          ((4 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x)) *
            (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)) : ℝ) : ℂ)).re =
        (starRingEnd ℂ (c p) * c q).re *
          ((2 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x))) *
           (2 * (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)))) := by
      intro x y
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    simp_rw [hre, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    have hre2 : (starRingEnd ℂ (c p) * c q * (A1D φ₁ p.1 q.1 * A1D φ₂ p.2 q.2 : ℂ)).re =
        (starRingEnd ℂ (c p) * c q).re * (A1D φ₁ p.1 q.1 * A1D φ₂ p.2 q.2) := by
      rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre2]
    simp only [A1D, intervalIntegral.integral_const_mul]
  have hcongr_int : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Φ (x, y) * ‖f (x, y)‖ ^ 2) =
      ∑ p ∈ S, ∑ q ∈ S,
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (starRingEnd ℂ (c p) * c q *
            ((4 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x)) *
              (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)) : ℝ) : ℂ)).re := by
    have hφ₁ : Continuous φ₁ := (bump1D_contDiff a₁ b₁).continuous
    have hφ₂ : Continuous φ₂ := (bump1D_contDiff a₂ b₂).continuous
    have hpt_cont_y : ∀ x (p q : ℕ+ × ℕ+), Continuous (fun y : ℝ =>
        (starRingEnd ℂ (c p) * c q *
          ((4 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x)) *
            (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)) : ℝ) : ℂ)).re) := by
      intro x p q
      exact Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul ((hφ₂.mul (by fun_prop)).mul (by fun_prop))))))
    have hpt_cont_z : ∀ p q : ℕ+ × ℕ+, Continuous (fun z : ℝ × ℝ =>
        (starRingEnd ℂ (c p) * c q *
          ((4 * (φ₁ z.2 * Real.sin (Real.pi * (p.1 : ℝ) * z.2) * Real.sin (Real.pi * (q.1 : ℝ) * z.2)) *
            (φ₂ z.1 * Real.sin (Real.pi * (p.2 : ℝ) * z.1) * Real.sin (Real.pi * (q.2 : ℝ) * z.1)) : ℝ) : ℂ)).re) := by
      intro p q
      have h1 : Continuous (fun z : ℝ × ℝ => φ₁ z.2) := hφ₁.comp continuous_snd
      have h2 : Continuous (fun z : ℝ × ℝ => φ₂ z.1) := hφ₂.comp continuous_fst
      exact Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul ((h1.mul (by fun_prop)).mul (by fun_prop))).mul
          ((h2.mul (by fun_prop)).mul (by fun_prop))))))
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, Φ (x, y) * ‖f (x, y)‖ ^ 2) =
        ∑ p ∈ S, ∑ q ∈ S, ∫ y in (0 : ℝ)..1,
          (starRingEnd ℂ (c p) * c q *
            ((4 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x)) *
              (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)) : ℝ) : ℂ)).re := by
      intro x
      simp_rw [hexp_pt]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun p _ => intervalIntegral.integral_finsetSum fun q _ =>
          (hpt_cont_y x p q).intervalIntegrable 0 1
      · intro p _
        exact (continuous_finsetSum S fun q _ => hpt_cont_y x p q).intervalIntegrable 0 1
    simp_rw [hinner]
    have hx_cont : ∀ p q : ℕ+ × ℕ+, ContinuousOn
        (fun x : ℝ => ∫ y in (0 : ℝ)..1,
          (starRingEnd ℂ (c p) * c q *
            ((4 * (φ₁ x * Real.sin (Real.pi * (p.1 : ℝ) * x) * Real.sin (Real.pi * (q.1 : ℝ) * x)) *
              (φ₂ y * Real.sin (Real.pi * (p.2 : ℝ) * y) * Real.sin (Real.pi * (q.2 : ℝ) * y)) : ℝ) : ℂ)).re)
        (Set.Icc (0 : ℝ) 1) := fun p q =>
      continuousOn_intervalIntegral_Icc (hpt_cont_z p q).continuousOn
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => intervalIntegral.integral_finsetSum fun q _ => ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hx_cont p q
    · intro p _
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_finsetSum S fun q _ => hx_cont p q
  rw [hcongr_int]
  refine le_of_eq ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (hint_xy p q).symm

end BumpAndGram

section JarnikCircle

private def distSq2 (p q : ℕ+ × ℕ+) : ℤ :=
  ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2

private lemma distSq2_symm (p q : ℕ+ × ℕ+) : distSq2 p q = distSq2 q p := by
  simp only [distSq2]
  ring

private lemma jarnik_triangle_identity (x₁ y₁ x₂ y₂ x₃ y₃ : ℤ)
    (h12 : x₂ ^ 2 + y₂ ^ 2 = x₁ ^ 2 + y₁ ^ 2)
    (h13 : x₃ ^ 2 + y₃ ^ 2 = x₁ ^ 2 + y₁ ^ 2) :
    4 * (x₁ ^ 2 + y₁ ^ 2) * ((x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)) ^ 2 =
      ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2) *
        ((x₃ - x₂) ^ 2 + (y₃ - y₂) ^ 2) := by
  have hc1 : 2 * ((x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)) * x₁ =
      ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2) * (y₂ - y₁) -
        ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * (y₃ - y₁) := by
    linear_combination (y₃ - y₁) * h12 - (y₂ - y₁) * h13
  have hc2 : 2 * ((x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)) * y₁ =
      ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * (x₃ - x₁) -
        ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2) * (x₂ - x₁) := by
    linear_combination (x₂ - x₁) * h13 - (x₃ - x₁) * h12
  calc 4 * (x₁ ^ 2 + y₁ ^ 2) * ((x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)) ^ 2
      = (2 * ((x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)) * x₁) ^ 2 +
          (2 * ((x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)) * y₁) ^ 2 := by ring
    _ = (((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2) * (y₂ - y₁) -
          ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * (y₃ - y₁)) ^ 2 +
        (((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * (x₃ - x₁) -
          ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2) * (x₂ - x₁)) ^ 2 := by rw [hc1, hc2]
    _ = ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2) *
          ((x₃ - x₂) ^ 2 + (y₃ - y₂) ^ 2) := by ring

private lemma jarnik_no_three_in_ball {R : ℕ} (hR : 1 ≤ R)
    {p₁ p₂ p₃ : ℕ+ × ℕ+}
    (hp₁ : p₁ ∈ circleModes R) (hp₂ : p₂ ∈ circleModes R) (hp₃ : p₃ ∈ circleModes R)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hd12 : distSq2 p₁ p₂ ^ 3 < (R : ℤ)) (hd13 : distSq2 p₁ p₃ ^ 3 < (R : ℤ)) : False := by
  have hr1 : (p₁.1 : ℤ) ^ 2 + (p₁.2 : ℤ) ^ 2 = (R : ℤ) := by
    exact_mod_cast mem_circleModes.mp hp₁
  have hr2 : (p₂.1 : ℤ) ^ 2 + (p₂.2 : ℤ) ^ 2 = (R : ℤ) := by
    exact_mod_cast mem_circleModes.mp hp₂
  have hr3 : (p₃.1 : ℤ) ^ 2 + (p₃.2 : ℤ) ^ 2 = (R : ℤ) := by
    exact_mod_cast mem_circleModes.mp hp₃
  have hid := jarnik_triangle_identity (p₁.1 : ℤ) (p₁.2 : ℤ) (p₂.1 : ℤ) (p₂.2 : ℤ)
    (p₃.1 : ℤ) (p₃.2 : ℤ) (hr2.trans hr1.symm) (hr3.trans hr1.symm)
  rw [hr1] at hid
  let d12 := distSq2 p₁ p₂
  let d13 := distSq2 p₁ p₃
  let d23 := distSq2 p₂ p₃
  have hd_pos : ∀ a b : ℕ+ × ℕ+, a ≠ b → 0 < distSq2 a b := by
    intro a b hab
    have hnn : 0 ≤ distSq2 a b := by dsimp [distSq2]; positivity
    refine lt_of_le_of_ne hnn ?_
    intro hz
    have h1 : ((a.1 : ℤ) - (b.1 : ℤ)) ^ 2 ≤ 0 := by
      have hs : 0 ≤ ((a.2 : ℤ) - (b.2 : ℤ)) ^ 2 := sq_nonneg _
      dsimp [distSq2] at hz; linarith only [hz, hs]
    have ha1 : (a.1 : ℤ) = (b.1 : ℤ) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
    have h2 : ((a.2 : ℤ) - (b.2 : ℤ)) ^ 2 ≤ 0 := by
      have hs : 0 ≤ ((a.1 : ℤ) - (b.1 : ℤ)) ^ 2 := sq_nonneg _
      dsimp [distSq2] at hz; linarith only [hz, hs]
    have ha2 : (a.2 : ℤ) = (b.2 : ℤ) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))
    exact hab (Prod.ext (PNat.coe_injective (by exact_mod_cast ha1))
      (PNat.coe_injective (by exact_mod_cast ha2)))
  have hp12 : 0 < d12 := hd_pos p₁ p₂ h12
  have hp13 : 0 < d13 := hd_pos p₁ p₃ h13
  have hp23 : 0 < d23 := hd_pos p₂ p₃ h23
  have hΔ : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((p₃.2 : ℤ) - (p₁.2 : ℤ)) -
      ((p₃.1 : ℤ) - (p₁.1 : ℤ)) * ((p₂.2 : ℤ) - (p₁.2 : ℤ)) ≠ 0 := by
    intro hz
    rw [hz, sq, mul_zero] at hid
    have hprod : d12 * d13 * d23 = 0 := by
      calc d12 * d13 * d23
          = (((p₂.1 : ℤ) - (p₁.1 : ℤ)) ^ 2 + ((p₂.2 : ℤ) - (p₁.2 : ℤ)) ^ 2) *
              (((p₃.1 : ℤ) - (p₁.1 : ℤ)) ^ 2 + ((p₃.2 : ℤ) - (p₁.2 : ℤ)) ^ 2) *
              (((p₃.1 : ℤ) - (p₂.1 : ℤ)) ^ 2 + ((p₃.2 : ℤ) - (p₂.2 : ℤ)) ^ 2) := by
            dsimp [d12, d13, d23, distSq2]; ring
        _ = 0 := hid.symm
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact hp12.ne' h'
      · exact hp13.ne' h'
    · exact hp23.ne' h
  have hΔ_sq : 1 ≤ (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((p₃.2 : ℤ) - (p₁.2 : ℤ)) -
      ((p₃.1 : ℤ) - (p₁.1 : ℤ)) * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) ^ 2 := by
    rw [← sq_abs (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((p₃.2 : ℤ) - (p₁.2 : ℤ)) -
      ((p₃.1 : ℤ) - (p₁.1 : ℤ)) * ((p₂.2 : ℤ) - (p₁.2 : ℤ)))]
    exact one_le_pow₀ (Int.one_le_abs hΔ)
  have h23_le : d23 ≤ 2 * (d12 + d13) := by
    dsimp [d23, d12, d13, distSq2]
    have hx_nn : 0 ≤ (((p₃.1 : ℤ) - (p₁.1 : ℤ)) + ((p₂.1 : ℤ) - (p₁.1 : ℤ))) ^ 2 := sq_nonneg _
    have hy_nn : 0 ≤ (((p₃.2 : ℤ) - (p₁.2 : ℤ)) + ((p₂.2 : ℤ) - (p₁.2 : ℤ))) ^ 2 := sq_nonneg _
    have hid_sum : 2 * ((((p₂.1 : ℤ) - (p₁.1 : ℤ)) ^ 2 + ((p₂.2 : ℤ) - (p₁.2 : ℤ)) ^ 2) +
          (((p₃.1 : ℤ) - (p₁.1 : ℤ)) ^ 2 + ((p₃.2 : ℤ) - (p₁.2 : ℤ)) ^ 2)) -
        (((p₃.1 : ℤ) - (p₂.1 : ℤ)) ^ 2 + ((p₃.2 : ℤ) - (p₂.2 : ℤ)) ^ 2) =
        (((p₃.1 : ℤ) - (p₁.1 : ℤ)) + ((p₂.1 : ℤ) - (p₁.1 : ℤ))) ^ 2 +
          (((p₃.2 : ℤ) - (p₁.2 : ℤ)) + ((p₂.2 : ℤ) - (p₁.2 : ℤ))) ^ 2 := by ring
    linarith only [hx_nn, hy_nn, hid_sum]
  let M := max d12 d13
  have hM_lt : M ^ 3 < (R : ℤ) := by
    rcases max_choice d12 d13 with h | h <;> rw [show M = _ from h]
    · exact hd12
    · exact hd13
  have hM_pos : 0 < M := lt_of_lt_of_le hp12 (le_max_left _ _)
  have hprod_le : d12 * d13 * d23 ≤ 4 * M ^ 3 := by
    have hd12M : d12 ≤ M := le_max_left _ _
    have hd13M : d13 ≤ M := le_max_right _ _
    have hd23M : d23 ≤ 4 * M := by linarith only [h23_le, hd12M, hd13M]
    have h1 : d12 * d13 ≤ M * M := mul_le_mul hd12M hd13M hp13.le hM_pos.le
    calc d12 * d13 * d23 ≤ (M * M) * (4 * M) :=
          mul_le_mul h1 hd23M hp23.le (mul_nonneg hM_pos.le hM_pos.le)
      _ = 4 * M ^ 3 := by ring
  have hprod_eq : 4 * (R : ℤ) * (((p₂.1 : ℤ) - (p₁.1 : ℤ)) * ((p₃.2 : ℤ) - (p₁.2 : ℤ)) -
      ((p₃.1 : ℤ) - (p₁.1 : ℤ)) * ((p₂.2 : ℤ) - (p₁.2 : ℤ))) ^ 2 = d12 * d13 * d23 := by
    dsimp [d12, d13, d23, distSq2]
    linear_combination hid
  have h4R_le : 4 * (R : ℤ) ≤ d12 * d13 * d23 := by
    rw [← hprod_eq]
    exact le_mul_of_one_le_right (by positivity) hΔ_sq
  linarith only [h4R_le, hprod_le, hM_lt]

private lemma octant1_slope {R : ℕ} {p₁ p₂ : ℕ+ × ℕ+}
    (hp₁ : p₁ ∈ circleModes R) (hp₂ : p₂ ∈ circleModes R)
    (ho₁ : (p₁.2 : ℕ) ≤ (p₁.1 : ℕ)) (ho₂ : (p₂.2 : ℕ) ≤ (p₂.1 : ℕ)) :
    |(p₁.1 : ℤ) - (p₂.1 : ℤ)| ≤ |(p₁.2 : ℤ) - (p₂.2 : ℤ)| := by
  have hr1 : (p₁.1 : ℤ) ^ 2 + (p₁.2 : ℤ) ^ 2 = (R : ℤ) := by
    exact_mod_cast mem_circleModes.mp hp₁
  have hr2 : (p₂.1 : ℤ) ^ 2 + (p₂.2 : ℤ) ^ 2 = (R : ℤ) := by
    exact_mod_cast mem_circleModes.mp hp₂
  have hmul : ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * ((p₁.1 : ℤ) + (p₂.1 : ℤ)) =
      -((p₁.2 : ℤ) - (p₂.2 : ℤ)) * ((p₁.2 : ℤ) + (p₂.2 : ℤ)) := by
    linarith
  have habs := congrArg abs hmul
  simp only [abs_mul, abs_neg] at habs
  have hp1_pos : (0 : ℤ) < (p₁.1 : ℤ) + (p₂.1 : ℤ) := by
    have : 1 ≤ (p₁.1 : ℕ) := p₁.1.pos
    have : 1 ≤ (p₂.1 : ℕ) := p₂.1.pos
    omega
  have hp2_pos : (0 : ℤ) < (p₁.2 : ℤ) + (p₂.2 : ℤ) := by
    have : 1 ≤ (p₁.2 : ℕ) := p₁.2.pos
    have : 1 ≤ (p₂.2 : ℕ) := p₂.2.pos
    omega
  have hsum_le : (p₁.2 : ℤ) + (p₂.2 : ℤ) ≤ (p₁.1 : ℤ) + (p₂.1 : ℤ) := by omega
  rw [abs_of_pos hp1_pos, abs_of_pos hp2_pos] at habs
  nlinarith [abs_nonneg ((p₁.1 : ℤ) - (p₂.1 : ℤ)), abs_nonneg ((p₁.2 : ℤ) - (p₂.2 : ℤ))]

private lemma octant_fiber_card_le_two {R δ : ℕ} (hδ : 1 ≤ δ) (hR : 8 * (δ : ℤ) ^ 6 < (R : ℤ)) :
    (∀ j : ℕ, ((circleModes R).filter (fun q => (q.2 : ℕ) ≤ (q.1 : ℕ) ∧ (q.2 : ℕ) / δ = j)).card ≤ 2) ∧
      (∀ j : ℕ, ((circleModes R).filter (fun q => (q.1 : ℕ) < (q.2 : ℕ) ∧ (q.1 : ℕ) / δ = j)).card ≤ 2) := by
  have hR_pos : 1 ≤ R := by
    have hδ6 : (1 : ℤ) ≤ (δ : ℤ) ^ 6 := one_le_pow₀ (by exact_mod_cast hδ)
    have h8 : (8 : ℤ) < (R : ℤ) := by linarith only [hR, hδ6]
    omega
  constructor
  · intro j
    by_contra hlt
    have h2 : 2 < ((circleModes R).filter (fun q => (q.2 : ℕ) ≤ (q.1 : ℕ) ∧ (q.2 : ℕ) / δ = j)).card :=
      lt_of_not_ge hlt
    rw [Finset.two_lt_card_iff] at h2
    obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23⟩ := h2
    simp only [Finset.mem_filter] at hp₁ hp₂ hp₃
    have hball : ∀ a b : ℕ+ × ℕ+, a ∈ circleModes R → b ∈ circleModes R →
        (a.2 : ℕ) ≤ (a.1 : ℕ) → (b.2 : ℕ) ≤ (b.1 : ℕ) →
        (a.2 : ℕ) / δ = j → (b.2 : ℕ) / δ = j → distSq2 a b ^ 3 < (R : ℤ) := by
      intro a b ha hb hoa hob hja hjb
      have hdiff_y : |(a.2 : ℤ) - (b.2 : ℤ)| < (δ : ℤ) := by
        have ha_mod := Nat.div_add_mod (a.2 : ℕ) δ
        have hb_mod := Nat.div_add_mod (b.2 : ℕ) δ
        have hma := Nat.mod_lt (a.2 : ℕ) (by omega : 0 < δ)
        have hmb := Nat.mod_lt (b.2 : ℕ) (by omega : 0 < δ)
        rw [hja] at ha_mod; rw [hjb] at hb_mod
        rw [abs_lt]
        omega
      have hdiff_x : |(a.1 : ℤ) - (b.1 : ℤ)| < (δ : ℤ) :=
        lt_of_le_of_lt (octant1_slope ha hb hoa hob) hdiff_y
      have hsq_x : ((a.1 : ℤ) - (b.1 : ℤ)) ^ 2 < (δ : ℤ) ^ 2 := by
        rw [← sq_abs ((a.1 : ℤ) - (b.1 : ℤ))]
        exact pow_lt_pow_left₀ hdiff_x (abs_nonneg _) (by norm_num)
      have hsq_y : ((a.2 : ℤ) - (b.2 : ℤ)) ^ 2 < (δ : ℤ) ^ 2 := by
        rw [← sq_abs ((a.2 : ℤ) - (b.2 : ℤ))]
        exact pow_lt_pow_left₀ hdiff_y (abs_nonneg _) (by norm_num)
      have hd_lt : distSq2 a b < 2 * (δ : ℤ) ^ 2 := by
        dsimp [distSq2]; linarith only [hsq_x, hsq_y]
      have hd_nn : 0 ≤ distSq2 a b := by dsimp [distSq2]; positivity
      have hpow : distSq2 a b ^ 3 < (2 * (δ : ℤ) ^ 2) ^ 3 := by gcongr
      linarith only [hpow, hR, show (2 * (δ : ℤ) ^ 2) ^ 3 = 8 * (δ : ℤ) ^ 6 by ring]
    exact jarnik_no_three_in_ball hR_pos hp₁.1 hp₂.1 hp₃.1 h12 h13 h23
      (hball p₁ p₂ hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2)
      (hball p₁ p₃ hp₁.1 hp₃.1 hp₁.2.1 hp₃.2.1 hp₁.2.2 hp₃.2.2)
  · intro j
    by_contra hlt
    have h2 : 2 < ((circleModes R).filter (fun q => (q.1 : ℕ) < (q.2 : ℕ) ∧ (q.1 : ℕ) / δ = j)).card :=
      lt_of_not_ge hlt
    rw [Finset.two_lt_card_iff] at h2
    obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23⟩ := h2
    simp only [Finset.mem_filter] at hp₁ hp₂ hp₃
    have hball : ∀ a b : ℕ+ × ℕ+, a ∈ circleModes R → b ∈ circleModes R →
        (a.1 : ℕ) < (a.2 : ℕ) → (b.1 : ℕ) < (b.2 : ℕ) →
        (a.1 : ℕ) / δ = j → (b.1 : ℕ) / δ = j → distSq2 a b ^ 3 < (R : ℤ) := by
      intro a b ha hb hoa hob hja hjb
      have hsa : (a.2, a.1) ∈ circleModes R := mem_circleModes.mpr (by
        rw [add_comm]; exact mem_circleModes.mp ha)
      have hsb : (b.2, b.1) ∈ circleModes R := mem_circleModes.mpr (by
        rw [add_comm]; exact mem_circleModes.mp hb)
      have hdiff_x : |(a.1 : ℤ) - (b.1 : ℤ)| < (δ : ℤ) := by
        have ha_mod := Nat.div_add_mod (a.1 : ℕ) δ
        have hb_mod := Nat.div_add_mod (b.1 : ℕ) δ
        have hma := Nat.mod_lt (a.1 : ℕ) (by omega : 0 < δ)
        have hmb := Nat.mod_lt (b.1 : ℕ) (by omega : 0 < δ)
        rw [hja] at ha_mod; rw [hjb] at hb_mod
        rw [abs_lt]; omega
      have hslope : |(a.2 : ℤ) - (b.2 : ℤ)| ≤ |(a.1 : ℤ) - (b.1 : ℤ)| :=
        octant1_slope hsa hsb hoa.le hob.le
      have hdiff_y : |(a.2 : ℤ) - (b.2 : ℤ)| < (δ : ℤ) :=
        lt_of_le_of_lt hslope hdiff_x
      have hsq_x : ((a.1 : ℤ) - (b.1 : ℤ)) ^ 2 < (δ : ℤ) ^ 2 := by
        rw [← sq_abs ((a.1 : ℤ) - (b.1 : ℤ))]
        exact pow_lt_pow_left₀ hdiff_x (abs_nonneg _) (by norm_num)
      have hsq_y : ((a.2 : ℤ) - (b.2 : ℤ)) ^ 2 < (δ : ℤ) ^ 2 := by
        rw [← sq_abs ((a.2 : ℤ) - (b.2 : ℤ))]
        exact pow_lt_pow_left₀ hdiff_y (abs_nonneg _) (by norm_num)
      have hd_lt : distSq2 a b < 2 * (δ : ℤ) ^ 2 := by
        dsimp [distSq2]; linarith only [hsq_x, hsq_y]
      have hd_nn : 0 ≤ distSq2 a b := by dsimp [distSq2]; positivity
      have hpow : distSq2 a b ^ 3 < (2 * (δ : ℤ) ^ 2) ^ 3 := by gcongr
      linarith only [hpow, hR, show (2 * (δ : ℤ) ^ 2) ^ 3 = 8 * (δ : ℤ) ^ 6 by ring]
    exact jarnik_no_three_in_ball hR_pos hp₁.1 hp₂.1 hp₃.1 h12 h13 h23
      (hball p₁ p₂ hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2)
      (hball p₁ p₃ hp₁.1 hp₃.1 hp₁.2.1 hp₃.2.1 hp₁.2.2 hp₃.2.2)

private lemma sum_inv_cube_le_two (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 3) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have htel : ∀ m : ℕ, 1 ≤ m →
          (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 3) ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ihm' =>
          by_cases hm' : m' = 0
          · subst hm'; norm_num
          · have hm1 : 1 ≤ m' := Nat.one_le_iff_ne_zero.mpr hm'
            have hle := ihm' hm1
            have hsplit : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm1
            have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm1
            have hm1_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
            have hstep : (1 : ℝ) / ((m' + 1 : ℕ) : ℝ) ^ 3 ≤
                1 / (m' : ℝ) - 1 / ((m' + 1 : ℕ) : ℝ) := by
              have hcast : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
              rw [hcast]
              have hdiff : 1 / (m' : ℝ) - 1 / ((m' : ℝ) + 1) = 1 / ((m' : ℝ) * ((m' : ℝ) + 1)) := by
                field_simp; ring
              rw [hdiff]
              refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
              have hsq : (m' : ℝ) ≤ ((m' : ℝ) + 1) ^ 2 := by
                have : 0 ≤ (m' : ℝ) := by positivity
                nlinarith only [hm'_ge1, this]
              calc (m' : ℝ) * ((m' : ℝ) + 1)
                  ≤ ((m' : ℝ) + 1) ^ 2 * ((m' : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right hsq (by positivity)
                _ = ((m' : ℝ) + 1) ^ 3 := by ring
            linarith
      have := htel (n + 1) (by omega)
      have hnn : 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma inter_cluster_row_sum_le {K c_goal : ℝ} (hK : 0 < K) (hc : 0 < c_goal) :
    ∃ δ : ℕ, 1 ≤ δ ∧ ∀ R : ℕ, 8 * δ ^ 6 + 1 ≤ R → ∀ p : ℕ+ × ℕ+, p ∈ circleModes R →
      (∑ q ∈ (circleModes R).filter (fun q => (R : ℤ) ≤ distSq2 p q ^ 3),
        K / ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3)) ≤ c_goal := by
  obtain ⟨N, hN⟩ := exists_nat_gt (28 * K / c_goal)
  let δ := max 1 N
  have hδ1 : 1 ≤ δ := le_max_left 1 N
  have hδ1r : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
  have hδ_bound : 28 * K / (δ : ℝ) ^ 3 ≤ c_goal := by
    have h1 : 28 * K / c_goal < (δ : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
    have hsq : (δ : ℝ) ≤ (δ : ℝ) ^ 2 := by nlinarith only [hδ1r]
    have h2 : (δ : ℝ) ≤ (δ : ℝ) ^ 3 := by nlinarith only [hδ1r, hsq]
    have h3 : 28 * K / c_goal ≤ (δ : ℝ) ^ 3 := le_trans h1.le h2
    rw [div_le_iff₀ (by positivity)] at h3 ⊢
    linarith only [h3, hc]
  refine ⟨δ, hδ1, fun R hR p _ => ?_⟩
  have hR_int : 8 * (δ : ℤ) ^ 6 < (R : ℤ) := by exact_mod_cast (by omega : 8 * δ ^ 6 < R)
  have hfib := octant_fiber_card_le_two hδ1 hR_int
  let far := (circleModes R).filter (fun q => (R : ℤ) ≤ distSq2 p q ^ 3)
  let oct1 := far.filter (fun q => (q.2 : ℕ) ≤ (q.1 : ℕ))
  let oct2 := far.filter (fun q => (q.1 : ℕ) < (q.2 : ℕ))
  have hdisj : Disjoint oct1 oct2 := Finset.disjoint_filter.mpr fun q _ h1 h2 => by omega
  have hunion : far = oct1 ∪ oct2 := by
    ext q
    simp only [oct1, oct2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      by_cases hle : (q.2 : ℕ) ≤ (q.1 : ℕ)
      · left; exact ⟨hq, hle⟩
      · right; exact ⟨hq, lt_of_not_ge hle⟩
    · rintro (h | h) <;> exact h.1
  let term : ℕ+ × ℕ+ → ℝ := fun q =>
    K / ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3)
  have hterm_nn : ∀ q, 0 ≤ term q := fun q => by dsimp [term]; positivity
  have hfar_term : ∀ q ∈ far, term q ≤ K / (δ : ℝ) ^ 3 := by
    intro q hq
    have hq_dist : (R : ℤ) ≤ distSq2 p q ^ 3 := (Finset.mem_filter.mp hq).2
    have h8 : 8 * (δ : ℤ) ^ 6 < distSq2 p q ^ 3 := lt_of_lt_of_le hR_int hq_dist
    have hd_gt : 2 * (δ : ℤ) ^ 2 < distSq2 p q := by
      by_contra hle
      have hle' : distSq2 p q ≤ 2 * (δ : ℤ) ^ 2 := le_of_not_gt hle
      have hd_nn : 0 ≤ distSq2 p q := by dsimp [distSq2]; positivity
      have hcub : distSq2 p q ^ 3 ≤ (2 * (δ : ℤ) ^ 2) ^ 3 := by gcongr
      linarith only [h8, hcub, show (2 * (δ : ℤ) ^ 2) ^ 3 = 8 * (δ : ℤ) ^ 6 by ring]
    have hmax : (δ : ℝ) ≤ max |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)| := by
      have hgt_int : (δ : ℤ) ^ 2 < max (((p.1 : ℤ) - (q.1 : ℤ)) ^ 2) (((p.2 : ℤ) - (q.2 : ℤ)) ^ 2) := by
        by_contra hle
        rw [not_lt, max_le_iff] at hle
        dsimp [distSq2] at hd_gt
        omega
      rcases lt_max_iff.mp hgt_int with h1 | h2
      · have h1r : (δ : ℝ) ^ 2 < |(p.1 : ℝ) - (q.1 : ℝ)| ^ 2 := by
          rw [sq_abs]; exact_mod_cast h1
        have : (δ : ℝ) < |(p.1 : ℝ) - (q.1 : ℝ)| := by nlinarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))]
        exact le_max_of_le_left this.le
      · have h2r : (δ : ℝ) ^ 2 < |(p.2 : ℝ) - (q.2 : ℝ)| ^ 2 := by
          rw [sq_abs]; exact_mod_cast h2
        have : (δ : ℝ) < |(p.2 : ℝ) - (q.2 : ℝ)| := by nlinarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]
        exact le_max_of_le_right this.le
    have hprod_ge : (δ : ℝ) ≤ (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) := by
      have h1 : 1 + |(p.1 : ℝ) - (q.1 : ℝ)| ≤
          (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) :=
        le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))])
      have h2 : 1 + |(p.2 : ℝ) - (q.2 : ℝ)| ≤
          (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) :=
        le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))])
      rcases le_max_iff.mp hmax with h | h <;> linarith
    dsimp [term]
    refine div_le_div_of_nonneg_left hK.le (by positivity) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ hδ_pos.le hprod_ge 3
  have hoct_bound : ∀ (S_o : Finset (ℕ+ × ℕ+)) (coord : ℕ+ × ℕ+ → ℕ)
      (hS_sub : S_o ⊆ far)
      (hfib_le : ∀ j : ℕ, (S_o.filter (fun q => coord q / δ = j)).card ≤ 2)
      (hcoord_dist : ∀ q ∈ S_o, |(coord p : ℝ) - (coord q : ℝ)| ≤
        max |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)|),
      (∑ q ∈ S_o, term q) ≤ 14 * K / (δ : ℝ) ^ 3 := by
    intro S_o coord hS_sub hfib_le hcoord_dist
    let j₀ := coord p / δ
    let J := S_o.image (fun q => coord q / δ)
    have hfib_sum : (∑ q ∈ S_o, term q) =
        ∑ j ∈ J, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q :=
      (Finset.sum_fiberwise_of_maps_to (s := S_o) (t := J) (g := fun q => coord q / δ)
        (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩) term).symm
    rw [hfib_sum]
    let J_near := J.filter (fun j => j ≤ j₀ + 1 ∧ j₀ ≤ j + 1)
    let J_hi := J.filter (fun j => j₀ + 2 ≤ j)
    let J_lo := J.filter (fun j => j + 2 ≤ j₀)
    have hJ_eq : J = J_near ∪ (J_hi ∪ J_lo) := by
      ext j
      simp only [J_near, J_hi, J_lo, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        by_cases h1 : j₀ + 2 ≤ j
        · right; left; exact ⟨hj, h1⟩
        · by_cases h2 : j + 2 ≤ j₀
          · right; right; exact ⟨hj, h2⟩
          · left; exact ⟨hj, by omega, by omega⟩
      · rintro (h | h | h) <;> exact h.1
    have hdisj1 : Disjoint J_near (J_hi ∪ J_lo) := by
      simp only [J_near, J_hi, J_lo, Finset.disjoint_left, Finset.mem_union, Finset.mem_filter]
      rintro j ⟨_, h1, h2⟩ (⟨_, h3⟩ | ⟨_, h4⟩) <;> omega
    have hdisj2 : Disjoint J_hi J_lo := by
      simp only [J_hi, J_lo, Finset.disjoint_left, Finset.mem_filter]
      rintro j ⟨_, h1⟩ ⟨_, h2⟩; omega
    have hle_union : (∑ j ∈ J, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) =
        (∑ j ∈ J_near, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) +
        ((∑ j ∈ J_hi, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) +
         (∑ j ∈ J_lo, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q)) := by
      rw [hJ_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hnear_le : (∑ j ∈ J_near, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
        6 * K / (δ : ℝ) ^ 3 := by
      have hcard_near : J_near.card ≤ 3 := by
        have hsub : J_near ⊆ Finset.Icc (j₀ - 1) (j₀ + 1) := by
          intro j hj
          have := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_Icc]
          omega
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Nat.card_Icc]
        omega
      have hterm_j : ∀ j ∈ J_near,
          (∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤ 2 * (K / (δ : ℝ) ^ 3) := by
        intro j _
        refine le_trans (Finset.sum_le_sum fun q hq =>
          hfar_term q (hS_sub (Finset.mem_filter.mp hq).1)) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le j) (by positivity)
      calc (∑ j ∈ J_near, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q)
          ≤ ∑ _ ∈ J_near, (2 * (K / (δ : ℝ) ^ 3)) := Finset.sum_le_sum hterm_j
        _ = (J_near.card : ℝ) * (2 * (K / (δ : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (2 * (K / (δ : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_near) (by positivity)
        _ = 6 * K / (δ : ℝ) ^ 3 := by ring
    have hhi_le : (∑ j ∈ J_hi, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
        4 * K / (δ : ℝ) ^ 3 := by
      let N_hi := if h : J_hi.Nonempty then J_hi.sup' h (fun j => j - j₀ - 1) else 0
      have hinj : ∀ a ∈ J_hi, ∀ b ∈ J_hi, a - j₀ - 1 = b - j₀ - 1 → a = b := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have hreidx : (∑ j ∈ J_hi, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
          ∑ k ∈ Finset.Icc 1 N_hi, 2 * (K / ((k : ℝ) ^ 3 * (δ : ℝ) ^ 3)) := by
        have hmap : ∀ j ∈ J_hi, j - j₀ - 1 ∈ Finset.Icc 1 N_hi := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_Icc]
          refine ⟨by omega, ?_⟩
          have hne : J_hi.Nonempty := ⟨j, hj⟩
          simp only [N_hi, dif_pos hne]
          exact Finset.le_sup' (fun i => i - j₀ - 1) hj
        have hsum_le_fib : ∀ j ∈ J_hi,
            (∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
              2 * (K / (((j - j₀ - 1 : ℕ) : ℝ) ^ 3 * (δ : ℝ) ^ 3)) := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          have hq_le : ∀ q ∈ S_o.filter (fun q => coord q / δ = j),
              term q ≤ K / (((j - j₀ - 1 : ℕ) : ℝ) ^ 3 * (δ : ℝ) ^ 3) := by
            intro q hq
            have hq_mem := Finset.mem_filter.mp hq
            have hq_div : coord q / δ = j := hq_mem.2
            have hp_lt : coord p < (j₀ + 1) * δ := by
              have hp_mod := Nat.div_add_mod (coord p) δ
              have hp_rem := Nat.mod_lt (coord p) (by omega : 0 < δ)
              dsimp [j₀]; nlinarith
            have hq_ge : j * δ ≤ coord q := by
              rw [← hq_div]; exact Nat.div_mul_le_self (coord q) δ
            have hnat : (j - j₀ - 1) * δ + coord p ≤ coord q := by
              have hsub : (j - j₀ - 1) + (j₀ + 1) = j := by omega
              have hmul : (j - j₀ - 1) * δ + (j₀ + 1) * δ = j * δ := by
                rw [← add_mul, hsub]
              linarith only [hmul, hp_lt, hq_ge]
            have hcoord_ge : ((j - j₀ - 1 : ℕ) : ℝ) * (δ : ℝ) ≤ |(coord p : ℝ) - (coord q : ℝ)| := by
              have h1' : (((j - j₀ - 1) * δ + coord p : ℕ) : ℝ) ≤ (coord q : ℝ) := by
                exact_mod_cast hnat
              push_cast at h1'
              have h1 : ((j - j₀ - 1 : ℕ) : ℝ) * (δ : ℝ) ≤ (coord q : ℝ) - (coord p : ℝ) := by
                linarith only [h1']
              rw [abs_sub_comm]
              exact le_trans h1 (le_abs_self _)
            have hmax_ge := le_trans hcoord_ge (hcoord_dist q hq_mem.1)
            have hprod_ge : ((j - j₀ - 1 : ℕ) : ℝ) * (δ : ℝ) ≤
                (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) := by
              have h1 : 1 + |(p.1 : ℝ) - (q.1 : ℝ)| ≤
                  (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) :=
                le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))])
              have h2 : 1 + |(p.2 : ℝ) - (q.2 : ℝ)| ≤
                  (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) :=
                le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))])
              rcases le_max_iff.mp hmax_ge with h | h <;> linarith only [h, h1, h2]
            dsimp [term]
            have hk_pos : (0 : ℝ) < ((j - j₀ - 1 : ℕ) : ℝ) := by
              have : 1 ≤ j - j₀ - 1 := by omega
              exact_mod_cast this
            refine div_le_div_of_nonneg_left hK.le (by positivity) ?_
            calc (((j - j₀ - 1 : ℕ) : ℝ) ^ 3 * (δ : ℝ) ^ 3)
                = (((j - j₀ - 1 : ℕ) : ℝ) * (δ : ℝ)) ^ 3 := by ring
              _ ≤ ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|)) ^ 3 :=
                  pow_le_pow_left₀ (by positivity) hprod_ge 3
              _ = (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3 := by ring
          refine le_trans (Finset.sum_le_sum hq_le) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le j) (by positivity)
        have hsum_img : (∑ j ∈ J_hi, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
            ∑ k ∈ J_hi.image (fun j => j - j₀ - 1), 2 * (K / ((k : ℝ) ^ 3 * (δ : ℝ) ^ 3)) := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_le_sum hsum_le_fib
        refine le_trans hsum_img (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity)
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        exact hmap j hj
      refine le_trans hreidx ?_
      have hfactor : (∑ k ∈ Finset.Icc 1 N_hi, 2 * (K / ((k : ℝ) ^ 3 * (δ : ℝ) ^ 3))) =
          (2 * K / (δ : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 N_hi, (1 : ℝ) / (k : ℝ) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfactor]
      calc (2 * K / (δ : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 N_hi, (1 : ℝ) / (k : ℝ) ^ 3
          ≤ (2 * K / (δ : ℝ) ^ 3) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_cube_le_two N_hi) (by positivity)
        _ = 4 * K / (δ : ℝ) ^ 3 := by ring
    have hlo_le : (∑ j ∈ J_lo, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
        4 * K / (δ : ℝ) ^ 3 := by
      let N_lo := if h : J_lo.Nonempty then J_lo.sup' h (fun j => j₀ - j - 1) else 0
      have hinj : ∀ a ∈ J_lo, ∀ b ∈ J_lo, j₀ - a - 1 = j₀ - b - 1 → a = b := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have hreidx : (∑ j ∈ J_lo, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
          ∑ k ∈ Finset.Icc 1 N_lo, 2 * (K / ((k : ℝ) ^ 3 * (δ : ℝ) ^ 3)) := by
        have hmap : ∀ j ∈ J_lo, j₀ - j - 1 ∈ Finset.Icc 1 N_lo := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_Icc]
          refine ⟨by omega, ?_⟩
          have hne : J_lo.Nonempty := ⟨j, hj⟩
          simp only [N_lo, dif_pos hne]
          exact Finset.le_sup' (fun i => j₀ - i - 1) hj
        have hsum_le_fib : ∀ j ∈ J_lo,
            (∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
              2 * (K / (((j₀ - j - 1 : ℕ) : ℝ) ^ 3 * (δ : ℝ) ^ 3)) := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          have hq_le : ∀ q ∈ S_o.filter (fun q => coord q / δ = j),
              term q ≤ K / (((j₀ - j - 1 : ℕ) : ℝ) ^ 3 * (δ : ℝ) ^ 3) := by
            intro q hq
            have hq_mem := Finset.mem_filter.mp hq
            have hq_div : coord q / δ = j := hq_mem.2
            have hq_lt : coord q < (j + 1) * δ := by
              have hq_mod := Nat.div_add_mod (coord q) δ
              have hq_rem := Nat.mod_lt (coord q) (by omega : 0 < δ)
              rw [hq_div] at hq_mod
              nlinarith
            have hp_ge : j₀ * δ ≤ coord p := Nat.div_mul_le_self (coord p) δ
            have hcoord_ge : ((j₀ - j - 1 : ℕ) : ℝ) * (δ : ℝ) ≤ |(coord p : ℝ) - (coord q : ℝ)| := by
              have hnat : (j₀ - j - 1) * δ + coord q ≤ coord p := by
                have hsub : (j₀ - j - 1) + (j + 1) = j₀ := by omega
                have hmul : (j₀ - j - 1) * δ + (j + 1) * δ = j₀ * δ := by
                  rw [← add_mul, hsub]
                linarith only [hmul, hq_lt, hp_ge]
              have h1' : (((j₀ - j - 1) * δ + coord q : ℕ) : ℝ) ≤ (coord p : ℝ) := by
                exact_mod_cast hnat
              push_cast at h1'
              have h1 : ((j₀ - j - 1 : ℕ) : ℝ) * (δ : ℝ) ≤ (coord p : ℝ) - (coord q : ℝ) := by
                linarith only [h1']
              exact le_trans h1 (le_abs_self _)
            have hmax_ge := le_trans hcoord_ge (hcoord_dist q hq_mem.1)
            have hprod_ge : ((j₀ - j - 1 : ℕ) : ℝ) * (δ : ℝ) ≤
                (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) := by
              have h1 : 1 + |(p.1 : ℝ) - (q.1 : ℝ)| ≤
                  (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) :=
                le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))])
              have h2 : 1 + |(p.2 : ℝ) - (q.2 : ℝ)| ≤
                  (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) :=
                le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))])
              rcases le_max_iff.mp hmax_ge with h | h <;> linarith only [h, h1, h2]
            dsimp [term]
            have hk_pos : (0 : ℝ) < ((j₀ - j - 1 : ℕ) : ℝ) := by
              have : 1 ≤ j₀ - j - 1 := by omega
              exact_mod_cast this
            refine div_le_div_of_nonneg_left hK.le (by positivity) ?_
            calc (((j₀ - j - 1 : ℕ) : ℝ) ^ 3 * (δ : ℝ) ^ 3)
                = (((j₀ - j - 1 : ℕ) : ℝ) * (δ : ℝ)) ^ 3 := by ring
              _ ≤ ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|)) ^ 3 :=
                  pow_le_pow_left₀ (by positivity) hprod_ge 3
              _ = (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3 := by ring
          refine le_trans (Finset.sum_le_sum hq_le) ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le j) (by positivity)
        have hsum_img : (∑ j ∈ J_lo, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) ≤
            ∑ k ∈ J_lo.image (fun j => j₀ - j - 1), 2 * (K / ((k : ℝ) ^ 3 * (δ : ℝ) ^ 3)) := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_le_sum hsum_le_fib
        refine le_trans hsum_img (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity)
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        exact hmap j hj
      refine le_trans hreidx ?_
      have hfactor : (∑ k ∈ Finset.Icc 1 N_lo, 2 * (K / ((k : ℝ) ^ 3 * (δ : ℝ) ^ 3))) =
          (2 * K / (δ : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 N_lo, (1 : ℝ) / (k : ℝ) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfactor]
      calc (2 * K / (δ : ℝ) ^ 3) * ∑ k ∈ Finset.Icc 1 N_lo, (1 : ℝ) / (k : ℝ) ^ 3
          ≤ (2 * K / (δ : ℝ) ^ 3) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_cube_le_two N_lo) (by positivity)
        _ = 4 * K / (δ : ℝ) ^ 3 := by ring
    rw [hle_union]
    calc (∑ j ∈ J_near, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) +
          ((∑ j ∈ J_hi, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q) +
           (∑ j ∈ J_lo, ∑ q ∈ S_o.filter (fun q => coord q / δ = j), term q))
        ≤ 6 * K / (δ : ℝ) ^ 3 + (4 * K / (δ : ℝ) ^ 3 + 4 * K / (δ : ℝ) ^ 3) :=
          add_le_add hnear_le (add_le_add hhi_le hlo_le)
      _ = 14 * K / (δ : ℝ) ^ 3 := by ring
  have hoct1 : (∑ q ∈ oct1, term q) ≤ 14 * K / (δ : ℝ) ^ 3 := by
    refine hoct_bound oct1 (fun q => (q.2 : ℕ)) (Finset.filter_subset _ _) (fun j => ?_)
      (fun q _ => le_max_right _ _)
    have hsub : oct1.filter (fun q => (q.2 : ℕ) / δ = j) ⊆
        (circleModes R).filter (fun q => (q.2 : ℕ) ≤ (q.1 : ℕ) ∧ (q.2 : ℕ) / δ = j) := by
      intro q hq
      simp only [oct1, far, Finset.mem_filter] at hq ⊢
      exact ⟨hq.1.1.1, hq.1.2, hq.2⟩
    exact le_trans (Finset.card_le_card hsub) (hfib.1 j)
  have hoct2 : (∑ q ∈ oct2, term q) ≤ 14 * K / (δ : ℝ) ^ 3 := by
    refine hoct_bound oct2 (fun q => (q.1 : ℕ)) (Finset.filter_subset _ _) (fun j => ?_)
      (fun q _ => le_max_left _ _)
    have hsub : oct2.filter (fun q => (q.1 : ℕ) / δ = j) ⊆
        (circleModes R).filter (fun q => (q.1 : ℕ) < (q.2 : ℕ) ∧ (q.1 : ℕ) / δ = j) := by
      intro q hq
      simp only [oct2, far, Finset.mem_filter] at hq ⊢
      exact ⟨hq.1.1.1, hq.1.2, hq.2⟩
    exact le_trans (Finset.card_le_card hsub) (hfib.2 j)
  calc (∑ q ∈ far, term q)
      = (∑ q ∈ oct1, term q) + (∑ q ∈ oct2, term q) := by
          rw [hunion, Finset.sum_union hdisj]
    _ ≤ 14 * K / (δ : ℝ) ^ 3 + 14 * K / (δ : ℝ) ^ 3 := add_le_add hoct1 hoct2
    _ = 28 * K / (δ : ℝ) ^ 3 := by ring
    _ ≤ c_goal := hδ_bound

private lemma paired_gram_lower
    (S : Finset (ℕ+ × ℕ+)) (near : ℕ+ × ℕ+ → Finset (ℕ+ × ℕ+))
    (partner : ℕ+ × ℕ+ → ℕ+ × ℕ+) (G : ℕ+ × ℕ+ → ℕ+ × ℕ+ → ℝ)
    (c : ℕ+ × ℕ+ → ℂ) {c_pair : ℝ} (_hc_pair_pos : 0 < c_pair)
    (hc_norm : (∑ p ∈ S, ‖c p‖ ^ 2) = 1)
    (hG_symm : ∀ p q, G p q = G q p)
    (hG_pair : ∀ p q : ℕ+ × ℕ+, p ≠ q → ∀ a b : ℂ,
      c_pair * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
        ‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q +
          2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re)
    (hnear_symm : ∀ p ∈ S, ∀ q ∈ near p, p ∈ near q)
    (hpartner_mem : ∀ p ∈ S, (near p).Nonempty →
      partner p ∈ near p ∧ partner p ∈ S ∧ partner p ≠ p ∧
      near p = {partner p} ∧ partner (partner p) = p)
    (hrow : ∀ p ∈ S, (∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), |G p q|) ≤ c_pair / 2) :
    c_pair / 2 ≤ ∑ p ∈ S, ∑ q ∈ S, (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re := by
  classical
  have hsplit_inner : ∀ p ∈ S,
      (∑ q ∈ S, (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re) =
        (‖c p‖ ^ 2 * G p p +
          if h : (near p).Nonempty then (starRingEnd ℂ (c p) * c (partner p) * (G p (partner p) : ℂ)).re
          else 0) +
        ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
          (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re := by
    intro p hp
    have hdiag_term : (starRingEnd ℂ (c p) * c p * (G p p : ℂ)).re = ‖c p‖ ^ 2 * G p p := by
      rw [mul_comm (starRingEnd ℂ (c p)) (c p), Complex.mul_conj', ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hne : (near p).Nonempty
    · obtain ⟨hpmem, hp_S, hp_ne, hsing, _⟩ := hpartner_mem p hp hne
      have hpart_S : S = insert p (insert (partner p) (S.filter (fun q => q ≠ p ∧ q ∉ near p))) := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hq
          by_cases hqp : q = p
          · left; exact hqp
          · by_cases hqn : q ∈ near p
            · right; left; rw [hsing] at hqn; exact Finset.mem_singleton.mp hqn
            · right; right; exact ⟨hq, hqp, hqn⟩
        · rintro (rfl | rfl | hq)
          · exact hp
          · exact hp_S
          · exact hq.1
      have hnot1 : p ∉ insert (partner p) (S.filter (fun q => q ≠ p ∧ q ∉ near p)) := by
        simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and]
        exact ⟨hp_ne.symm, fun _ h => False.elim (h rfl)⟩
      have hnot2 : partner p ∉ S.filter (fun q => q ≠ p ∧ q ∉ near p) := by
        simp only [Finset.mem_filter, not_and, not_not]
        exact fun _ _ => hpmem
      nth_rw 1 [hpart_S]
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, dif_pos hne, hdiag_term, add_assoc]
    · have hpart_S : S = insert p (S.filter (fun q => q ≠ p ∧ q ∉ near p)) := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hq
          by_cases hqp : q = p
          · left; exact hqp
          · right; refine ⟨hq, hqp, ?_⟩
            intro hn; exact hne ⟨q, hn⟩
        · rintro (rfl | hq)
          · exact hp
          · exact hq.1
      nth_rw 1 [hpart_S]
      rw [Finset.sum_insert (by simp only [Finset.mem_filter, not_and]; exact fun _ h => False.elim (h rfl)),
        dif_neg hne, add_zero, hdiag_term]
  have hsum_eq : (∑ p ∈ S, ∑ q ∈ S, (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re) =
      (∑ p ∈ S, (‖c p‖ ^ 2 * G p p +
        if h : (near p).Nonempty then (starRingEnd ℂ (c p) * c (partner p) * (G p (partner p) : ℂ)).re
        else 0)) +
      ∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
        (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit_inner
  have hpartner_sum :
      (∑ p ∈ S, ‖c p‖ ^ 2 * G p p) =
        ∑ p ∈ S, (if (near p).Nonempty then
          (1 / 2 : ℝ) * (‖c p‖ ^ 2 * G p p + ‖c (partner p)‖ ^ 2 * G (partner p) (partner p))
          else ‖c p‖ ^ 2 * G p p) := by
    have hsplit_S : (∑ p ∈ S, ‖c p‖ ^ 2 * G p p) =
        (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2 * G p p) +
        (∑ p ∈ S.filter (fun p => ¬ (near p).Nonempty), ‖c p‖ ^ 2 * G p p) :=
      (Finset.sum_filter_add_sum_filter_not S (fun p => (near p).Nonempty)
        (fun p => ‖c p‖ ^ 2 * G p p)).symm
    have hinv : (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2 * G p p) =
        ∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c (partner p)‖ ^ 2 * G (partner p) (partner p) := by
      refine Finset.sum_bij (fun p _ => partner p) ?_ ?_ ?_
        (fun p hp => by simp only [Finset.mem_filter] at hp; rw [(hpartner_mem p hp.1 hp.2).2.2.2.2])
      · intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        obtain ⟨hpmem, hq_S, _, _, _⟩ := hpartner_mem p hp.1 hp.2
        exact ⟨hq_S, p, hnear_symm p hp.1 (partner p) hpmem⟩
      · intro p₁ hp₁ p₂ hp₂ hpeq
        simp only [Finset.mem_filter] at hp₁ hp₂
        have hb₁ := (hpartner_mem p₁ hp₁.1 hp₁.2).2.2.2.2
        have hb₂ := (hpartner_mem p₂ hp₂.1 hp₂.2).2.2.2.2
        rw [← hb₁, ← hb₂, hpeq]
      · intro q hq
        simp only [Finset.mem_filter] at hq
        obtain ⟨hqmem, hp_S, _, _, hqback⟩ := hpartner_mem q hq.1 hq.2
        exact ⟨partner q, Finset.mem_filter.mpr ⟨hp_S, q, hnear_symm q hq.1 (partner q) hqmem⟩, hqback⟩
    have hhalf : (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2 * G p p) =
        ∑ p ∈ S.filter (fun p => (near p).Nonempty),
          (1 / 2 : ℝ) * (‖c p‖ ^ 2 * G p p + ‖c (partner p)‖ ^ 2 * G (partner p) (partner p)) := by
      have h2 : (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2 * G p p) +
          (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2 * G p p) =
          ∑ p ∈ S.filter (fun p => (near p).Nonempty),
            (‖c p‖ ^ 2 * G p p + ‖c (partner p)‖ ^ 2 * G (partner p) (partner p)) := by
        nth_rw 2 [hinv]
        rw [Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      linarith only [h2]
    rw [hsplit_S, hhalf]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => (near p).Nonempty)
      (fun p => if (near p).Nonempty then
        (1 / 2 : ℝ) * (‖c p‖ ^ 2 * G p p + ‖c (partner p)‖ ^ 2 * G (partner p) (partner p))
        else ‖c p‖ ^ 2 * G p p)]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [if_pos (Finset.mem_filter.mp hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [if_neg (Finset.mem_filter.mp hp).2]
  have hcluster_lower :
      c_pair ≤ ∑ p ∈ S, (‖c p‖ ^ 2 * G p p +
        if h : (near p).Nonempty then (starRingEnd ℂ (c p) * c (partner p) * (G p (partner p) : ℂ)).re
        else 0) := by
    rw [Finset.sum_add_distrib, hpartner_sum, ← Finset.sum_add_distrib]
    have hnorm_sum_inv : (∑ p ∈ S, if (near p).Nonempty then
        (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) else ‖c p‖ ^ 2) = 1 := by
      have hsplit_n : (∑ p ∈ S, ‖c p‖ ^ 2) =
          (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2) +
          (∑ p ∈ S.filter (fun p => ¬ (near p).Nonempty), ‖c p‖ ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not S (fun p => (near p).Nonempty) (fun p => ‖c p‖ ^ 2)).symm
      have hinv_n : (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2) =
          ∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c (partner p)‖ ^ 2 := by
        refine Finset.sum_bij (fun p _ => partner p) ?_ ?_ ?_
          (fun p hp => by simp only [Finset.mem_filter] at hp; rw [(hpartner_mem p hp.1 hp.2).2.2.2.2])
        · intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          obtain ⟨hpmem, hp_S, _, _, _⟩ := hpartner_mem p hp.1 hp.2
          exact ⟨hp_S, p, hnear_symm p hp.1 (partner p) hpmem⟩
        · intro p₁ hp₁ p₂ hp₂ hpeq
          simp only [Finset.mem_filter] at hp₁ hp₂
          have hb₁ := (hpartner_mem p₁ hp₁.1 hp₁.2).2.2.2.2
          have hb₂ := (hpartner_mem p₂ hp₂.1 hp₂.2).2.2.2.2
          rw [← hb₁, ← hb₂, hpeq]
        · intro q hq
          simp only [Finset.mem_filter] at hq
          obtain ⟨hqmem, hp_S, _, _, hqback⟩ := hpartner_mem q hq.1 hq.2
          exact ⟨partner q, Finset.mem_filter.mpr ⟨hp_S, q, hnear_symm q hq.1 (partner q) hqmem⟩, hqback⟩
      have hhalf_n : (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2) =
          ∑ p ∈ S.filter (fun p => (near p).Nonempty), (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) := by
        have h2 : (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2) +
            (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2) =
            ∑ p ∈ S.filter (fun p => (near p).Nonempty), (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) := by
          nth_rw 2 [hinv_n]; rw [Finset.sum_add_distrib]
        rw [← Finset.mul_sum]; linarith only [h2]
      symm
      calc (1 : ℝ) = ∑ p ∈ S, ‖c p‖ ^ 2 := hc_norm.symm
        _ = (∑ p ∈ S.filter (fun p => (near p).Nonempty), ‖c p‖ ^ 2) +
              (∑ p ∈ S.filter (fun p => ¬ (near p).Nonempty), ‖c p‖ ^ 2) := hsplit_n
        _ = (∑ p ∈ S.filter (fun p => (near p).Nonempty),
                (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2)) +
              (∑ p ∈ S.filter (fun p => ¬ (near p).Nonempty), ‖c p‖ ^ 2) := by rw [hhalf_n]
        _ = (∑ p ∈ S.filter (fun p => (near p).Nonempty),
                if (near p).Nonempty then (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) else ‖c p‖ ^ 2) +
              (∑ p ∈ S.filter (fun p => ¬ (near p).Nonempty),
                if (near p).Nonempty then (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) else ‖c p‖ ^ 2) := by
              congr 1
              · refine Finset.sum_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.mp hp).2]
              · refine Finset.sum_congr rfl fun p hp => by rw [if_neg (Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ S, if (near p).Nonempty then
              (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) else ‖c p‖ ^ 2 :=
              Finset.sum_filter_add_sum_filter_not S (fun p => (near p).Nonempty)
                (fun p => if (near p).Nonempty then (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) else ‖c p‖ ^ 2)
    calc c_pair = c_pair * 1 := (mul_one _).symm
      _ = c_pair * ∑ p ∈ S, (if (near p).Nonempty then
            (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) else ‖c p‖ ^ 2) := by
            rw [hnorm_sum_inv]
      _ = ∑ p ∈ S, c_pair * (if (near p).Nonempty then
            (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c (partner p)‖ ^ 2) else ‖c p‖ ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ S, ((if (near p).Nonempty then
            (1 / 2 : ℝ) * (‖c p‖ ^ 2 * G p p + ‖c (partner p)‖ ^ 2 * G (partner p) (partner p))
            else ‖c p‖ ^ 2 * G p p) +
          if h : (near p).Nonempty then (starRingEnd ℂ (c p) * c (partner p) * (G p (partner p) : ℂ)).re
          else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          by_cases hne : (near p).Nonempty
          · simp only [if_pos hne, dif_pos hne]
            have hp_ne : p ≠ partner p := (hpartner_mem p hp hne).2.2.1.symm
            have h2 := hG_pair p (partner p) hp_ne (c p) (c (partner p))
            linarith only [h2]
          · simp only [if_neg hne, dif_neg hne, add_zero]
            have hother : ∃ q : ℕ+ × ℕ+, q ≠ p := by
              refine ⟨(p.1 + 1, p.2), ?_⟩
              intro h
              have h1 : ((p.1 + 1 : ℕ+) : ℕ) = (p.1 : ℕ) := congrArg PNat.val (congrArg Prod.fst h)
              simp at h1
            obtain ⟨q, hqp⟩ := hother
            have h1 := hG_pair p q hqp.symm (c p) 0
            simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero, zero_mul, mul_zero, Complex.zero_re] at h1
            exact h1
  have hinter_le :
      |∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
        (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re| ≤ c_pair / 2 := by
    have hre_bnd : ∀ p q : ℕ+ × ℕ+,
        |(starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re| ≤
          (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c q‖ ^ 2) * |G p q| := by
      intro p q
      have hre : (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re =
          (starRingEnd ℂ (c p) * c q).re * G p q := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hcs : |(starRingEnd ℂ (c p) * c q).re| ≤ ‖c p‖ * ‖c q‖ := by
        calc |(starRingEnd ℂ (c p) * c q).re| ≤ ‖starRingEnd ℂ (c p) * c q‖ :=
              Complex.abs_re_le_norm _
          _ = ‖c p‖ * ‖c q‖ := by rw [norm_mul, Complex.norm_conj]
      have ham : ‖c p‖ * ‖c q‖ ≤ (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c q‖ ^ 2) := by
        nlinarith [sq_nonneg (‖c p‖ - ‖c q‖)]
      rw [hre, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_trans hcs ham) (abs_nonneg _)
    have hsplit_bnd :
        (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
          (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c q‖ ^ 2) * |G p q|) =
        (1 / 2 : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2 * ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), |G p q|) +
        (1 / 2 : ℝ) * (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), ‖c q‖ ^ 2 * |G p q|) := by
      have h1 : ∀ p, (∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
            (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c q‖ ^ 2) * |G p q|) =
          (1 / 2 : ℝ) * (‖c p‖ ^ 2 * ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), |G p q|) +
          (1 / 2 : ℝ) * (∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), ‖c q‖ ^ 2 * |G p q|) := by
        intro p
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hterm1 : (∑ p ∈ S, ‖c p‖ ^ 2 * ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), |G p q|) ≤
        c_pair / 2 := by
      calc (∑ p ∈ S, ‖c p‖ ^ 2 * ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), |G p q|)
          ≤ ∑ p ∈ S, ‖c p‖ ^ 2 * (c_pair / 2) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hrow p hp) (sq_nonneg _)
        _ = c_pair / 2 := by rw [← Finset.sum_mul, hc_norm, one_mul]
    have hterm2 : (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), ‖c q‖ ^ 2 * |G p q|) ≤
        c_pair / 2 := by
      have hswap : (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), ‖c q‖ ^ 2 * |G p q|) =
          ∑ q ∈ S, ‖c q‖ ^ 2 * ∑ p ∈ S.filter (fun p => p ≠ q ∧ p ∉ near q), |G q p| := by
        have hrew1 : (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), ‖c q‖ ^ 2 * |G p q|) =
            ∑ p ∈ S, ∑ q ∈ S, if (q ≠ p ∧ q ∉ near p) then ‖c q‖ ^ 2 * |G p q| else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_filter]
        rw [hrew1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hiff : (q ≠ p ∧ q ∉ near p) ↔ (p ≠ q ∧ p ∉ near q) := by
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1.symm, fun hn => h2 (hnear_symm q hq p hn)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1.symm, fun hn => h2 (hnear_symm p hp q hn)⟩
        by_cases hcond : p ≠ q ∧ p ∉ near q
        · have hcond' := hiff.mpr hcond
          rw [if_pos hcond', if_pos hcond, hG_symm p q]
        · have hcond' : ¬ (q ≠ p ∧ q ∉ near p) := fun h => hcond (hiff.mp h)
          simp only [hcond', hcond, ↓reduceIte]
      rw [hswap]
      calc (∑ q ∈ S, ‖c q‖ ^ 2 * ∑ p ∈ S.filter (fun p => p ≠ q ∧ p ∉ near q), |G q p|)
          ≤ ∑ q ∈ S, ‖c q‖ ^ 2 * (c_pair / 2) :=
            Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hrow q hq) (sq_nonneg _)
        _ = c_pair / 2 := by rw [← Finset.sum_mul, hc_norm, one_mul]
    calc |∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
          (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re|
        ≤ ∑ p ∈ S, |∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
            (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
            |(starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re| :=
            Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p),
            (1 / 2 : ℝ) * (‖c p‖ ^ 2 + ‖c q‖ ^ 2) * |G p q| :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hre_bnd p q
      _ = (1 / 2 : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2 * ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), |G p q|) +
          (1 / 2 : ℝ) * (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), ‖c q‖ ^ 2 * |G p q|) :=
            hsplit_bnd
      _ ≤ (1 / 2 : ℝ) * (c_pair / 2) + (1 / 2 : ℝ) * (c_pair / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
              (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
      _ = c_pair / 2 := by ring
  rw [hsum_eq]
  linarith only [hcluster_lower, (abs_le.mp hinter_le).1]

private lemma circle_cluster_near_bound {R : ℕ} (hR_pos : 1 ≤ R)
    (S : Finset (ℕ+ × ℕ+)) (hS_mem : ∀ p ∈ S, p ∈ circleModes R)
    (G : ℕ+ × ℕ+ → ℕ+ × ℕ+ → ℝ) (c : ℕ+ × ℕ+ → ℂ) {K c_pair : ℝ}
    (hK_pos : 0 < K) (hc_pair_pos : 0 < c_pair)
    (hc_norm : (∑ p ∈ S, ‖c p‖ ^ 2) = 1)
    (hG_symm : ∀ p q, G p q = G q p)
    (hG_decay : ∀ p q, |G p q| ≤ K / ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 *
      (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3))
    (hG_pair : ∀ p q : ℕ+ × ℕ+, p ≠ q → ∀ a b : ℂ,
      c_pair * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
        ‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q +
          2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re)
    (hrow_sum : ∀ p ∈ S,
      (∑ q ∈ S.filter (fun q => (R : ℤ) ≤ distSq2 p q ^ 3),
        K / ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 * (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3)) ≤ c_pair / 2) :
    c_pair / 2 ≤ ∑ p ∈ S, ∑ q ∈ S, (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re := by
  classical
  let near : ℕ+ × ℕ+ → Finset (ℕ+ × ℕ+) :=
    fun p => S.filter (fun q => q ≠ p ∧ distSq2 p q ^ 3 < (R : ℤ))
  have hnear_card : ∀ p ∈ S, (near p).card ≤ 1 := by
    intro p hp
    by_contra hlt
    have h1 : 1 < (near p).card := lt_of_not_ge hlt
    rw [Finset.one_lt_card] at h1
    obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := h1
    simp only [near, Finset.mem_filter] at hq₁ hq₂
    exact jarnik_no_three_in_ball hR_pos (hS_mem p hp) (hS_mem q₁ hq₁.1) (hS_mem q₂ hq₂.1)
      hq₁.2.1.symm hq₂.2.1.symm hq12 hq₁.2.2 hq₂.2.2
  have hnear_symm : ∀ p ∈ S, ∀ q ∈ near p, p ∈ near q := by
    intro p hp q hq
    simp only [near, Finset.mem_filter] at hq ⊢
    refine ⟨hp, hq.2.1.symm, ?_⟩
    rw [distSq2_symm]
    exact hq.2.2
  let partner (p : ℕ+ × ℕ+) : ℕ+ × ℕ+ :=
    if h : (near p).Nonempty then h.choose else p
  have hpartner_mem' : ∀ p ∈ S, (near p).Nonempty →
      partner p ∈ near p ∧ partner p ∈ S ∧ partner p ≠ p ∧
      near p = {partner p} ∧ partner (partner p) = p := by
    intro p hp hne
    have hmem : partner p ∈ near p := by simp [partner, dif_pos hne, hne.choose_spec]
    have hf := Finset.mem_filter.mp hmem
    have hcard := hnear_card p hp
    have hsingleton : near p = {partner p} := by
      have : (near p).card = 1 := le_antisymm hcard (Finset.Nonempty.card_pos hne)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp this
      rw [hx] at hmem ⊢
      have : partner p = x := Finset.mem_singleton.mp hmem
      rw [this]
    have hq_mem : partner p ∈ S := hf.1
    have hp_in_q : p ∈ near (partner p) := hnear_symm p hp (partner p) hmem
    have hq_ne : (near (partner p)).Nonempty := ⟨p, hp_in_q⟩
    have hq_card := hnear_card (partner p) hq_mem
    have hq_sing : near (partner p) = {p} := by
      have : (near (partner p)).card = 1 := le_antisymm hq_card (Finset.Nonempty.card_pos hq_ne)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp this
      rw [hy] at hp_in_q ⊢
      have : p = y := Finset.mem_singleton.mp hp_in_q
      rw [this]
    have hp_back : partner (partner p) = p := by
      have hm : partner (partner p) ∈ near (partner p) := by
        simp [partner, dif_pos hq_ne, hq_ne.choose_spec]
      rw [hq_sing] at hm
      exact Finset.mem_singleton.mp hm
    exact ⟨hmem, hf.1, hf.2.1, hsingleton, hp_back⟩
  have hsub_far : ∀ p ∈ S, S.filter (fun q => q ≠ p ∧ q ∉ near p) ⊆
      S.filter (fun q => (R : ℤ) ≤ distSq2 p q ^ 3) := by
    intro p _ q hq
    simp only [Finset.mem_filter, near, not_and, not_lt] at hq ⊢
    exact ⟨hq.1, hq.2.2 hq.1 hq.2.1⟩
  have hrow' : ∀ p ∈ S,
      (∑ q ∈ S.filter (fun q => q ≠ p ∧ q ∉ near p), |G p q|) ≤ c_pair / 2 := by
    intro p hp
    refine le_trans (Finset.sum_le_sum fun q _ => hG_decay p q) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub_far p hp)
      fun q _ _ => div_nonneg hK_pos.le (mul_nonneg
        (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) 3)
        (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) 3))) ?_
    exact hrow_sum p hp
  exact paired_gram_lower S near partner G c hc_pair_pos hc_norm hG_symm hG_pair
    hnear_symm hpartner_mem' hrow'

private lemma circle_cluster_pair_bound
    (φ₁ φ₂ : ℝ → ℝ) (hφ₁_cont : Continuous φ₁) (hφ₁_nn : ∀ x, 0 ≤ φ₁ x)
    (hφ₂_cont : Continuous φ₂) (hφ₂_nn : ∀ x, 0 ≤ φ₂ x)
    (G : ℕ+ × ℕ+ → ℕ+ × ℕ+ → ℝ) (hG_def : ∀ p q, G p q = A1D φ₁ p.1 q.1 * A1D φ₂ p.2 q.2)
    {c₁ c₂ c_diag K ρ₁ ρ₂ ρ c_pair : ℝ} {M₀ : ℕ}
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₁ : ∀ m, c₁ ≤ A1D φ₁ m m) (hc₂ : ∀ m, c₂ ≤ A1D φ₂ m m)
    (hc_diag_pos : 0 < c_diag)
    (hK_pos : 0 < K) (hM0_bd : K / (1 + (M₀ : ℝ)) ^ 3 ≤ c_diag / 4)
    (hρ₁_nn : 0 ≤ ρ₁) (_hρ₂_nn : 0 ≤ ρ₂)
    (hρ₁ : ∀ m m' : ℕ+, m ≠ m' → Int.natAbs ((m : ℤ) - (m' : ℤ)) < M₀ →
      A1D φ₁ m m' ^ 2 ≤ ρ₁ * (A1D φ₁ m m * A1D φ₁ m' m'))
    (hρ₂ : ∀ m m' : ℕ+, m ≠ m' → Int.natAbs ((m : ℤ) - (m' : ℤ)) < M₀ →
      A1D φ₂ m m' ^ 2 ≤ ρ₂ * (A1D φ₂ m m * A1D φ₂ m' m'))
    (hρ_eq : ρ = max ρ₁ ρ₂) (hρ_nn : 0 ≤ ρ)
    (hc_pair_eq : c_pair = min (1 / 2) (1 - Real.sqrt ρ) * c_diag)
    (hsqrt_lt : Real.sqrt ρ < 1)
    (hG_diag : ∀ p, c_diag ≤ G p p)
    (hG_decay : ∀ p q, |G p q| ≤ K / ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 *
      (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3))
    (p q : ℕ+ × ℕ+) (hpq : p ≠ q) (a b : ℂ) :
    c_pair * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
      ‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q +
        2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re := by
  have hre : (starRingEnd ℂ a * b * (G p q : ℂ)).re = (starRingEnd ℂ a * b).re * G p q := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hcs_c : |(starRingEnd ℂ a * b).re| ≤ ‖a‖ * ‖b‖ := by
    calc |(starRingEnd ℂ a * b).re| ≤ ‖starRingEnd ℂ a * b‖ := Complex.abs_re_le_norm _
      _ = ‖a‖ * ‖b‖ := by rw [norm_mul, Complex.norm_conj]
  by_cases hfar : M₀ ≤ Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) ∨
      M₀ ≤ Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ))
  · have hG_le : |G p q| ≤ c_diag / 4 := by
      refine le_trans (hG_decay p q) (le_trans ?_ hM0_bd)
      refine div_le_div_of_nonneg_left hK_pos.le (by positivity) ?_
      rcases hfar with h1 | h2
      · have h1r : (M₀ : ℝ) ≤ |(p.1 : ℝ) - (q.1 : ℝ)| := by
          calc (M₀ : ℝ) ≤ ((Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) : ℤ) : ℝ) := by exact_mod_cast h1
            _ = |((p.1 : ℤ) : ℝ) - ((q.1 : ℤ) : ℝ)| := by rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
            _ = |(p.1 : ℝ) - (q.1 : ℝ)| := by rw [Int.cast_natCast, Int.cast_natCast]
        have hpow1 : (1 + (M₀ : ℝ)) ^ 3 ≤ (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        have h2ge : 1 ≤ (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3 :=
          one_le_pow₀ (by linarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ))])
        exact le_mul_of_one_le_right (by positivity) h2ge |>.trans' hpow1
      · have h2r : (M₀ : ℝ) ≤ |(p.2 : ℝ) - (q.2 : ℝ)| := by
          calc (M₀ : ℝ) ≤ ((Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) : ℤ) : ℝ) := by exact_mod_cast h2
            _ = |((p.2 : ℤ) : ℝ) - ((q.2 : ℤ) : ℝ)| := by rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
            _ = |(p.2 : ℝ) - (q.2 : ℝ)| := by rw [Int.cast_natCast, Int.cast_natCast]
        have hpow2 : (1 + (M₀ : ℝ)) ^ 3 ≤ (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        have h1ge : 1 ≤ (1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 :=
          one_le_pow₀ (by linarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))])
        exact le_mul_of_one_le_left (by positivity) h1ge |>.trans' hpow2
    have hcross : |2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re| ≤
        (c_diag / 4) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [hre, abs_mul, abs_mul, abs_of_pos two_pos]
      have h2ab : 2 * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      calc 2 * (|(starRingEnd ℂ a * b).re| * |G p q|)
          ≤ 2 * ((‖a‖ * ‖b‖) * (c_diag / 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcs_c hG_le (abs_nonneg _) (by positivity)) two_pos.le
        _ = (2 * (‖a‖ * ‖b‖)) * (c_diag / 4) := by ring
        _ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (c_diag / 4) :=
            mul_le_mul_of_nonneg_right h2ab (by positivity)
        _ = (c_diag / 4) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by ring
    have hlo := (abs_le.mp hcross).1
    have hGp := hG_diag p
    have hGq := hG_diag q
    have h1 : (1 / 2 : ℝ) * c_diag * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
        ‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q + 2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re := by
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
    have hc_le : c_pair ≤ (1 / 2 : ℝ) * c_diag := by
      rw [hc_pair_eq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hc_diag_pos.le
    exact le_trans (mul_le_mul_of_nonneg_right hc_le (by positivity)) h1
  · rw [not_or, not_le, not_le] at hfar
    have hG_cs : G p q ^ 2 ≤ ρ * (G p p * G q q) := by
      have hA1 : A1D φ₁ p.1 q.1 ^ 2 ≤ A1D φ₁ p.1 p.1 * A1D φ₁ q.1 q.1 :=
        A1D_cauchySchwarz hφ₁_cont hφ₁_nn p.1 q.1
      have hA2 : A1D φ₂ p.2 q.2 ^ 2 ≤ A1D φ₂ p.2 p.2 * A1D φ₂ q.2 q.2 :=
        A1D_cauchySchwarz hφ₂_cont hφ₂_nn p.2 q.2
      have h1_nn : 0 ≤ A1D φ₁ p.1 p.1 * A1D φ₁ q.1 q.1 :=
        mul_nonneg (le_trans hc₁_pos.le (hc₁ p.1)) (le_trans hc₁_pos.le (hc₁ q.1))
      have h2_nn : 0 ≤ A1D φ₂ p.2 p.2 * A1D φ₂ q.2 q.2 :=
        mul_nonneg (le_trans hc₂_pos.le (hc₂ p.2)) (le_trans hc₂_pos.le (hc₂ q.2))
      have hG_nn : 0 ≤ G p p * G q q :=
        mul_nonneg (le_trans hc_diag_pos.le (hG_diag p)) (le_trans hc_diag_pos.le (hG_diag q))
      by_cases h1 : p.1 ≠ q.1
      · have hs1 := hρ₁ p.1 q.1 h1 hfar.1
        calc G p q ^ 2 = A1D φ₁ p.1 q.1 ^ 2 * A1D φ₂ p.2 q.2 ^ 2 := by rw [hG_def]; ring
          _ ≤ (ρ₁ * (A1D φ₁ p.1 p.1 * A1D φ₁ q.1 q.1)) * (A1D φ₂ p.2 p.2 * A1D φ₂ q.2 q.2) :=
              mul_le_mul hs1 hA2 (sq_nonneg _) (mul_nonneg hρ₁_nn h1_nn)
          _ = ρ₁ * (G p p * G q q) := by rw [hG_def p p, hG_def q q]; ring
          _ ≤ ρ * (G p p * G q q) := by rw [hρ_eq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hG_nn
      · have h2 : p.2 ≠ q.2 := by
          intro h2eq; apply hpq; ext <;> [exact not_ne_iff.mp h1; exact h2eq]
        have hs2 := hρ₂ p.2 q.2 h2 hfar.2
        calc G p q ^ 2 = A1D φ₁ p.1 q.1 ^ 2 * A1D φ₂ p.2 q.2 ^ 2 := by rw [hG_def]; ring
          _ ≤ (A1D φ₁ p.1 p.1 * A1D φ₁ q.1 q.1) * (ρ₂ * (A1D φ₂ p.2 p.2 * A1D φ₂ q.2 q.2)) :=
              mul_le_mul hA1 hs2 (sq_nonneg _) h1_nn
          _ = ρ₂ * (G p p * G q q) := by rw [hG_def p p, hG_def q q]; ring
          _ ≤ ρ * (G p p * G q q) := by rw [hρ_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hG_nn
    have hGp_nn : 0 ≤ G p p := le_trans hc_diag_pos.le (hG_diag p)
    have hGq_nn : 0 ≤ G q q := le_trans hc_diag_pos.le (hG_diag q)
    have hsqrt_bnd : |G p q| ≤ Real.sqrt ρ * (Real.sqrt (G p p) * Real.sqrt (G q q)) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hGp_nn, ← Real.sqrt_mul hρ_nn]
      refine Real.sqrt_le_sqrt ?_
      simpa [mul_assoc] using hG_cs
    have hcross : |2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re| ≤
        Real.sqrt ρ * (‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q) := by
      rw [hre, abs_mul, abs_mul, abs_of_pos two_pos]
      have ham : 2 * (‖a‖ * Real.sqrt (G p p) * (‖b‖ * Real.sqrt (G q q))) ≤
          ‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q := by
        have hsq : 0 ≤ (‖a‖ * Real.sqrt (G p p) - ‖b‖ * Real.sqrt (G q q)) ^ 2 := sq_nonneg _
        have hg1 : Real.sqrt (G p p) ^ 2 = G p p := Real.sq_sqrt hGp_nn
        have hg2 : Real.sqrt (G q q) ^ 2 = G q q := Real.sq_sqrt hGq_nn
        nlinarith
      calc 2 * (|(starRingEnd ℂ a * b).re| * |G p q|)
          ≤ 2 * ((‖a‖ * ‖b‖) * (Real.sqrt ρ * (Real.sqrt (G p p) * Real.sqrt (G q q)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcs_c hsqrt_bnd (abs_nonneg _) (by positivity)) two_pos.le
        _ = Real.sqrt ρ * (2 * (‖a‖ * Real.sqrt (G p p) * (‖b‖ * Real.sqrt (G q q)))) := by ring
        _ ≤ Real.sqrt ρ * (‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q) :=
            mul_le_mul_of_nonneg_left ham (Real.sqrt_nonneg _)
    have hlo := (abs_le.mp hcross).1
    have h1 : (1 - Real.sqrt ρ) * (‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q) ≤
        ‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q + 2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re := by
      linarith
    have h2 : (1 - Real.sqrt ρ) * c_diag * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
        (1 - Real.sqrt ρ) * (‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q) := by
      have hGp := hG_diag p
      have hGq := hG_diag q
      have hsub_nn : 0 ≤ 1 - Real.sqrt ρ := by linarith
      calc (1 - Real.sqrt ρ) * c_diag * (‖a‖ ^ 2 + ‖b‖ ^ 2)
          = (1 - Real.sqrt ρ) * (‖a‖ ^ 2 * c_diag + ‖b‖ ^ 2 * c_diag) := by ring
        _ ≤ (1 - Real.sqrt ρ) * (‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hsub_nn
            · exact mul_le_mul_of_nonneg_left hGp (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_left hGq (sq_nonneg _)
    have hc_le : c_pair ≤ (1 - Real.sqrt ρ) * c_diag := by
      rw [hc_pair_eq]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hc_diag_pos.le
    exact le_trans (mul_le_mul_of_nonneg_right hc_le (by positivity)) (le_trans h2 h1)

private lemma circle_cluster_gram_lower {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    {V : Set (ℝ × ℝ)} (hV_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ V)
    (hV_sq : V ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hV_meas : MeasurableSet V) :
    ∃ R₀ : ℕ, ∃ c_large : ℝ, 0 < c_large ∧
      ∀ R : ℕ, R₀ ≤ R → ∀ c : ℕ+ × ℕ+ → ℂ,
        (∑ p ∈ circleModes R, ‖c p‖ ^ 2) = 1 →
        c_large ≤ ∫ p in V, ‖∑ q ∈ circleModes R, c q * sineMode q.1 q.2 p‖ ^ 2 := by
  obtain ⟨φ₁, hφ₁_eq⟩ : ∃ φ₁ : ℝ → ℝ, φ₁ = bump1D a₁ b₁ := ⟨bump1D a₁ b₁, rfl⟩
  obtain ⟨φ₂, hφ₂_eq⟩ : ∃ φ₂ : ℝ → ℝ, φ₂ = bump1D a₂ b₂ := ⟨bump1D a₂ b₂, rfl⟩
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := A1D_pos_lower ha₁ hab₁ hb₁
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := A1D_pos_lower ha₂ hab₂ hb₂
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := A1D_decay ha₁ hab₁ hb₁
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := A1D_decay ha₂ hab₂ hb₂
  have hc₁' : ∀ m, c₁ ≤ A1D φ₁ m m := fun m => by rw [hφ₁_eq]; exact hc₁ m
  have hc₂' : ∀ m, c₂ ≤ A1D φ₂ m m := fun m => by rw [hφ₂_eq]; exact hc₂ m
  have hK₁' : ∀ m m', |A1D φ₁ m m'| ≤ K₁ / (1 + |(m : ℝ) - (m' : ℝ)|) ^ 3 :=
    fun m m' => by rw [hφ₁_eq]; exact hK₁ m m'
  have hK₂' : ∀ m m', |A1D φ₂ m m'| ≤ K₂ / (1 + |(m : ℝ) - (m' : ℝ)|) ^ 3 :=
    fun m m' => by rw [hφ₂_eq]; exact hK₂ m m'
  obtain ⟨c_diag, hc_diag_eq, hc_diag_pos⟩ : ∃ c_diag : ℝ, c_diag = c₁ * c₂ ∧ 0 < c_diag :=
    ⟨c₁ * c₂, rfl, mul_pos hc₁_pos hc₂_pos⟩
  obtain ⟨K, hK_eq, hK_pos⟩ : ∃ K : ℝ, K = K₁ * K₂ ∧ 0 < K :=
    ⟨K₁ * K₂, rfl, mul_pos hK₁_pos hK₂_pos⟩
  obtain ⟨M₀, hM0_bd⟩ : ∃ M₀ : ℕ, K / (1 + (M₀ : ℝ)) ^ 3 ≤ c_diag / 4 := by
    let M₀ : ℕ := Nat.ceil ((4 * K / c_diag) ^ ((1 : ℝ) / 3)) + 1
    refine ⟨M₀, ?_⟩
    have h1 : (4 * K / c_diag) ^ ((1 : ℝ) / 3) ≤ (M₀ : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have h3 : 4 * K / c_diag ≤ (M₀ : ℝ) ^ 3 := by
      have hnn : 0 ≤ 4 * K / c_diag := by positivity
      calc 4 * K / c_diag = ((4 * K / c_diag) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
        _ ≤ (M₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have hpow : 4 * K / c_diag ≤ (1 + (M₀ : ℝ)) ^ 3 := by
      refine le_trans h3 (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    rw [div_le_iff₀ (by positivity)] at hpow ⊢
    linarith
  obtain ⟨ρ₁, hρ₁_nn, hρ₁_lt, hρ₁⟩ := A1D_strict_gap ha₁ hab₁ hb₁ M₀
  obtain ⟨ρ₂, hρ₂_nn, hρ₂_lt, hρ₂⟩ := A1D_strict_gap ha₂ hab₂ hb₂ M₀
  have hρ₁' : ∀ m m' : ℕ+, m ≠ m' → Int.natAbs ((m : ℤ) - (m' : ℤ)) < M₀ →
      A1D φ₁ m m' ^ 2 ≤ ρ₁ * (A1D φ₁ m m * A1D φ₁ m' m') :=
    fun m m' hmm' hlt => by rw [hφ₁_eq]; exact hρ₁ m m' hmm' hlt
  have hρ₂' : ∀ m m' : ℕ+, m ≠ m' → Int.natAbs ((m : ℤ) - (m' : ℤ)) < M₀ →
      A1D φ₂ m m' ^ 2 ≤ ρ₂ * (A1D φ₂ m m * A1D φ₂ m' m') :=
    fun m m' hmm' hlt => by rw [hφ₂_eq]; exact hρ₂ m m' hmm' hlt
  obtain ⟨ρ, hρ_eq, hρ_nn, hρ_lt⟩ : ∃ ρ : ℝ, ρ = max ρ₁ ρ₂ ∧ 0 ≤ ρ ∧ ρ < 1 :=
    ⟨max ρ₁ ρ₂, rfl, le_max_of_le_left hρ₁_nn, max_lt hρ₁_lt hρ₂_lt⟩
  have hsqrt_lt : Real.sqrt ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hρ_lt
  obtain ⟨c_pair, hc_pair_eq, hc_pair_pos⟩ :
      ∃ c_pair : ℝ, c_pair = min (1 / 2) (1 - Real.sqrt ρ) * c_diag ∧ 0 < c_pair :=
    ⟨min (1 / 2) (1 - Real.sqrt ρ) * c_diag, rfl,
      mul_pos (lt_min (by norm_num) (by linarith)) hc_diag_pos⟩
  obtain ⟨δ, hδ1, hrow_sum⟩ := inter_cluster_row_sum_le hK_pos (show 0 < c_pair / 2 by linarith)
  refine ⟨8 * δ ^ 6 + 1, c_pair / 2, by linarith, fun R hR c hc_norm => ?_⟩
  have hR_pos : 1 ≤ R := by
    have : 1 ≤ δ := hδ1
    have : 1 ≤ 8 * δ ^ 6 + 1 := by omega
    omega
  obtain ⟨G, hG_eq⟩ : ∃ G : ℕ+ × ℕ+ → ℕ+ × ℕ+ → ℝ,
      ∀ p q, G p q = A1D φ₁ p.1 q.1 * A1D φ₂ p.2 q.2 :=
    ⟨fun p q => A1D φ₁ p.1 q.1 * A1D φ₂ p.2 q.2, fun _ _ => rfl⟩
  have hG_symm : ∀ p q, G p q = G q p := by
    intro p q
    rw [hG_eq, hG_eq]
    simp only [A1D]
    congr 1 <;> [congr 1; congr 1] <;> refine intervalIntegral.integral_congr fun x _ => by ring
  have hG_diag : ∀ p, c_diag ≤ G p p := fun p => by
    rw [hG_eq, hc_diag_eq]
    exact mul_le_mul (hc₁' p.1) (hc₂' p.2) hc₂_pos.le (le_trans hc₁_pos.le (hc₁' p.1))
  have hG_decay : ∀ p q, |G p q| ≤ K / ((1 + |(p.1 : ℝ) - (q.1 : ℝ)|) ^ 3 *
      (1 + |(p.2 : ℝ) - (q.2 : ℝ)|) ^ 3) := by
    intro p q
    rw [hG_eq, hK_eq, abs_mul]
    refine le_trans (mul_le_mul (hK₁' p.1 q.1) (hK₂' p.2 q.2) (abs_nonneg _) (by positivity)) ?_
    rw [div_mul_div_comm]
  have hφ₁_cont : Continuous φ₁ := hφ₁_eq ▸ (bump1D_contDiff a₁ b₁).continuous
  have hφ₁_nn : ∀ x, 0 ≤ φ₁ x := fun x => hφ₁_eq ▸ bump1D_nonneg a₁ b₁ x
  have hφ₂_cont : Continuous φ₂ := hφ₂_eq ▸ (bump1D_contDiff a₂ b₂).continuous
  have hφ₂_nn : ∀ x, 0 ≤ φ₂ x := fun x => hφ₂_eq ▸ bump1D_nonneg a₂ b₂ x
  have hG_pair : ∀ p q : ℕ+ × ℕ+, p ≠ q → ∀ a b : ℂ,
      c_pair * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
        ‖a‖ ^ 2 * G p p + ‖b‖ ^ 2 * G q q +
          2 * (starRingEnd ℂ a * b * (G p q : ℂ)).re :=
    circle_cluster_pair_bound φ₁ φ₂ hφ₁_cont hφ₁_nn hφ₂_cont hφ₂_nn G hG_eq
      hc₁_pos hc₂_pos hc₁' hc₂' hc_diag_pos hK_pos hM0_bd hρ₁_nn hρ₂_nn hρ₁' hρ₂'
      hρ_eq hρ_nn hc_pair_eq hsqrt_lt hG_diag hG_decay
  have hgram : (∑ p ∈ circleModes R, ∑ q ∈ circleModes R,
      (starRingEnd ℂ (c p) * c q * (G p q : ℂ)).re) ≤
      ∫ p in V, ‖∑ q ∈ circleModes R, c q * sineMode q.1 q.2 p‖ ^ 2 := by
    have hg := gram_expand_on_box ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hV_sub hV_sq hV_meas (circleModes R) c
    simpa only [hG_eq, hφ₁_eq, hφ₂_eq, Complex.ofReal_mul] using hg
  refine le_trans ?_ hgram
  exact circle_cluster_near_bound hR_pos (circleModes R) (fun _ hp => hp) G c hK_pos hc_pair_pos
    hc_norm hG_symm hG_decay hG_pair (fun p hp => hrow_sum R hR p hp)

end JarnikCircle

section SmallEigenvalues

private lemma analyticOnNhd_finset_sum_real {α : Type*} (t : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ t, AnalyticOnNhd ℝ (f a) Set.univ) :
    AnalyticOnNhd ℝ (fun x : ℝ => ∑ a ∈ t, f a x) Set.univ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : ℝ => (0 : ℝ)) Set.univ)
  | @insert a s ha ih =>
    have ha' : AnalyticOnNhd ℝ (f a) Set.univ := hf a (Finset.mem_insert_self a s)
    have hs' : AnalyticOnNhd ℝ (fun x : ℝ => ∑ b ∈ s, f b x) Set.univ :=
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hfun : (fun x : ℝ => ∑ b ∈ insert a s, f b x) = (f a + fun x : ℝ => ∑ b ∈ s, f b x) := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact ha'.add hs'

private lemma analyticOnNhd_sin_mode_real (c : ℝ) (k : ℕ+) :
    AnalyticOnNhd ℝ (fun x : ℝ => c * Real.sin (Real.pi * (k : ℝ) * x)) Set.univ :=
  analyticOnNhd_const.mul
    (Real.analyticOnNhd_sin.comp (analyticOnNhd_const.mul analyticOnNhd_id)
      (Set.mapsTo_univ _ _))

private lemma real_sine_coeff_zero_of_vanish {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁)
    (hab₂ : a₂ < b₂) {S : Finset (ℕ+ × ℕ+)} (a : S → ℝ)
    (hvan : ∀ x ∈ Set.Ioo a₁ b₁, ∀ y ∈ Set.Ioo a₂ b₂,
      (∑ q : S, a q * Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
        Real.sin (Real.pi * (q.1.2 : ℝ) * y)) = 0) :
    ∀ q : S, a q = 0 := by
  have hy_slice : ∀ y ∈ Set.Ioo a₂ b₂, ∀ m₀ : ℕ+,
      (∑ q : S, (a q * (if q.1.1 = m₀ then (1 : ℝ) else 0)) *
        Real.sin (Real.pi * (q.1.2 : ℝ) * y)) = 0 := by
    intro y hy m₀
    let g : ℝ → ℝ := fun x => ∑ q : S,
      (a q * Real.sin (Real.pi * (q.1.2 : ℝ) * y)) * Real.sin (Real.pi * (q.1.1 : ℝ) * x)
    have hg_an : AnalyticOnNhd ℝ g Set.univ :=
      analyticOnNhd_finset_sum_real Finset.univ _ fun q _ =>
        analyticOnNhd_sin_mode_real _ q.1.1
    have hg_ev : g =ᶠ[𝓝 ((a₁ + b₁) / 2)] 0 := by
      filter_upwards [Ioo_mem_nhds (a := a₁) (b := b₁) (by linarith) (by linarith)] with x hx
      have hxy := hvan x hx y hy
      dsimp [g]
      rw [← hxy]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hg_all : ∀ x : ℝ, g x = 0 := fun x =>
      hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ _) hg_ev (Set.mem_univ x)
    have hint0 : (∫ x in (0 : ℝ)..1,
        g x * (2 * Real.sin (Real.pi * (m₀ : ℝ) * x))) = 0 := by
      simp [hg_all]
    have hint_eq : (∫ x in (0 : ℝ)..1,
        g x * (2 * Real.sin (Real.pi * (m₀ : ℝ) * x))) =
        ∑ q : S, (a q * (if q.1.1 = m₀ then (1 : ℝ) else 0)) *
          Real.sin (Real.pi * (q.1.2 : ℝ) * y) := by
      have hterm : (fun x : ℝ => g x * (2 * Real.sin (Real.pi * (m₀ : ℝ) * x))) =
          fun x => ∑ q : S,
            (a q * Real.sin (Real.pi * (q.1.2 : ℝ) * y)) *
              (2 * (Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
                Real.sin (Real.pi * (m₀ : ℝ) * x))) := by
        ext x
        dsimp [g]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hterm, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          sin_orthog_1d q.1.1 m₀]
        ring
      · intro q _
        exact Continuous.intervalIntegrable (by fun_prop) 0 1
    linarith [hint0, hint_eq]
  intro q₀
  let h : ℝ → ℝ := fun y =>
    ∑ q : S, (a q * (if q.1.1 = q₀.1.1 then (1 : ℝ) else 0)) *
      Real.sin (Real.pi * (q.1.2 : ℝ) * y)
  have hh_an : AnalyticOnNhd ℝ h Set.univ :=
    analyticOnNhd_finset_sum_real Finset.univ _ fun q _ =>
      analyticOnNhd_sin_mode_real _ q.1.2
  have hh_ev : h =ᶠ[𝓝 ((a₂ + b₂) / 2)] 0 := by
    filter_upwards [Ioo_mem_nhds (a := a₂) (b := b₂) (by linarith) (by linarith)] with y hy
    exact hy_slice y hy q₀.1.1
  have hh_all : ∀ y : ℝ, h y = 0 := fun y =>
    hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hh_ev (Set.mem_univ y)
  have hint0 : (∫ y in (0 : ℝ)..1,
      h y * (2 * Real.sin (Real.pi * (q₀.1.2 : ℝ) * y))) = 0 := by
    simp [hh_all]
  have hint_eq : (∫ y in (0 : ℝ)..1,
      h y * (2 * Real.sin (Real.pi * (q₀.1.2 : ℝ) * y))) = a q₀ := by
    have hterm : (fun y : ℝ => h y * (2 * Real.sin (Real.pi * (q₀.1.2 : ℝ) * y))) =
        fun y => ∑ q : S,
          (a q * (if q.1.1 = q₀.1.1 then (1 : ℝ) else 0)) *
            (2 * (Real.sin (Real.pi * (q.1.2 : ℝ) * y) *
              Real.sin (Real.pi * (q₀.1.2 : ℝ) * y))) := by
      ext y
      dsimp [h]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hterm, intervalIntegral.integral_finsetSum]
    · have hsum : (∑ q : S, (a q * (if q.1.1 = q₀.1.1 then (1 : ℝ) else 0)) *
          (2 * ∫ y in (0 : ℝ)..1,
            Real.sin (Real.pi * (q.1.2 : ℝ) * y) * Real.sin (Real.pi * (q₀.1.2 : ℝ) * y))) =
          ∑ q : S, if q = q₀ then a q else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [sin_orthog_1d q.1.2 q₀.1.2]
        by_cases hq : q = q₀
        · subst hq; simp
        · have hne : q.1.1 ≠ q₀.1.1 ∨ q.1.2 ≠ q₀.1.2 := by
            by_contra hall
            push Not at hall
            exact hq (Subtype.ext (Prod.ext hall.1 hall.2))
          rcases hne with h1 | h2
          · simp [hq, h1]
          · simp [hq, h2]
      calc ∑ q : S, ∫ y in (0 : ℝ)..1,
              (a q * (if q.1.1 = q₀.1.1 then (1 : ℝ) else 0)) *
                (2 * (Real.sin (Real.pi * (q.1.2 : ℝ) * y) *
                  Real.sin (Real.pi * (q₀.1.2 : ℝ) * y)))
          = ∑ q : S, (a q * (if q.1.1 = q₀.1.1 then (1 : ℝ) else 0)) *
              (2 * ∫ y in (0 : ℝ)..1,
                Real.sin (Real.pi * (q.1.2 : ℝ) * y) *
                  Real.sin (Real.pi * (q₀.1.2 : ℝ) * y)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ = ∑ q : S, if q = q₀ then a q else 0 := hsum
        _ = a q₀ := by simp
    · intro q _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
  linarith [hint0, hint_eq]

private lemma continuous_sineMode (m n : ℕ+) : Continuous (sineMode m n) := by
  unfold sineMode
  fun_prop

private lemma norm_sineMode_le (m n : ℕ+) (p : ℝ × ℝ) : ‖sineMode m n p‖ ≤ 2 := by
  unfold sineMode
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, h2n, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |Real.sin (Real.pi * (m : ℝ) * p.1)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (Real.pi * (n : ℝ) * p.2)| ≤ 1 := Real.abs_sin_le_one _
  nlinarith [abs_nonneg (Real.sin (Real.pi * (m : ℝ) * p.1)),
    abs_nonneg (Real.sin (Real.pi * (n : ℝ) * p.2))]

private lemma volume_unitSquare_Ioo :
    volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

private lemma small_eigenvalue_lower_finset {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (_ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (_hb₂ : b₂ < 1)
    {V : Set (ℝ × ℝ)} (hV_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ V)
    (hV_sq : V ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hV_meas : MeasurableSet V) (S : Finset (ℕ+ × ℕ+)) :
    ∃ c_R : ℝ, 0 < c_R ∧
      ∀ c : ℕ+ × ℕ+ → ℂ,
        (∑ p ∈ S, ‖c p‖ ^ 2) = 1 →
        c_R ≤ ∫ p in V, ‖∑ q ∈ S, c q * sineMode q.1 q.2 p‖ ^ 2 := by
  classical
  by_cases hSE : S = ∅
  · refine ⟨1, one_pos, fun c hc => ?_⟩
    simp [hSE] at hc
  obtain ⟨q_seed, hq_seed⟩ := Finset.nonempty_iff_ne_empty.mpr hSE
  let K_set : Set (S → ℂ) := {v : S → ℂ | (∑ q : S, ‖v q‖ ^ 2) = 1}
  have hK_ne : K_set.Nonempty := by
    refine ⟨fun q => if q.1 = q_seed then 1 else 0, ?_⟩
    show (∑ q : S, ‖if q.1 = q_seed then (1 : ℂ) else 0‖ ^ 2) = 1
    have hq0 : ∃ q₀ : S, q₀.1 = q_seed := ⟨⟨q_seed, hq_seed⟩, rfl⟩
    have : (∑ q : S, ‖if q.1 = q_seed then (1 : ℂ) else 0‖ ^ 2) =
        ∑ q : S, if q = ⟨q_seed, hq_seed⟩ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : q = ⟨q_seed, hq_seed⟩
      · subst h; simp
      · have h1 : q.1 ≠ q_seed := fun hh => h (Subtype.ext hh)
        simp [h, h1]
    rw [this]
    simp
  have hK_closed : IsClosed K_set := by
    have hcont : Continuous (fun v : S → ℂ => ∑ q : S, ‖v q‖ ^ 2) :=
      continuous_finsetSum Finset.univ fun q _ =>
        ((continuous_apply q).norm).pow 2
    exact isClosed_singleton.preimage hcont
  have hK_sub : K_set ⊆ Metric.closedBall 0 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro q
    have hsq : ‖v q‖ ^ 2 ≤ ∑ q' : S, ‖v q'‖ ^ 2 :=
      Finset.single_le_sum (fun q' _ => sq_nonneg ‖v q'‖) (Finset.mem_univ q)
    rw [hv] at hsq
    nlinarith [norm_nonneg (v q)]
  have hK_compact : IsCompact K_set :=
    (isCompact_closedBall (0 : S → ℂ) 1).of_isClosed_subset hK_closed hK_sub
  have hV_fin : volume V ≤ 1 := by
    calc volume V ≤ volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := measure_mono hV_sq
      _ = 1 := volume_unitSquare_Ioo
  have hV_lt_top : volume V < ⊤ := lt_of_le_of_lt hV_fin ENNReal.one_lt_top
  let F : (S → ℂ) → ℝ × ℝ → ℂ := fun v p => ∑ q : S, v q * sineMode q.1.1 q.1.2 p
  have hF_cont : ∀ v : S → ℂ, Continuous (F v) := fun v =>
    continuous_finsetSum Finset.univ fun q _ =>
      continuous_const.mul (continuous_sineMode q.1.1 q.1.2)
  have hF_int : ∀ v : S → ℂ, IntegrableOn (fun p => ‖F v p‖ ^ 2) V := fun v => by
    have hbnd : ∀ p : ℝ × ℝ, ‖‖F v p‖ ^ 2‖ ≤ (2 * (Fintype.card S : ℝ) * ‖v‖) ^ 2 := by
      intro p
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖F v p‖ ≤ ∑ q : S, ‖v q‖ * 2 := by
        calc ‖F v p‖ ≤ ∑ q : S, ‖v q * sineMode q.1.1 q.1.2 p‖ := norm_sum_le _ _
          _ ≤ ∑ q : S, ‖v q‖ * 2 := Finset.sum_le_sum fun q _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_sineMode_le _ _ _) (norm_nonneg _)
      have h2 : ∑ q : S, ‖v q‖ * 2 ≤ 2 * (Fintype.card S : ℝ) * ‖v‖ := by
        calc ∑ q : S, ‖v q‖ * 2 ≤ ∑ _q : S, ‖v‖ * 2 :=
              Finset.sum_le_sum fun q _ =>
                mul_le_mul_of_nonneg_right (norm_le_pi_norm v q) (by norm_num)
          _ = 2 * (Fintype.card S : ℝ) * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      exact pow_le_pow_left₀ (norm_nonneg _) (le_trans h1 h2) 2
    exact IntegrableOn.of_bound hV_lt_top
      (((hF_cont v).norm.pow 2).continuousOn.aestronglyMeasurable hV_meas) _
      (ae_of_all _ hbnd)
  let E_fun : (S → ℂ) → ℝ := fun v => ∫ p in V, ‖F v p‖ ^ 2
  have hE_cont : Continuous E_fun := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let N : ℝ := Fintype.card S
    let L : ℝ := 2 * N + 1
    let M : ℝ := 2 * L * (‖u‖ + 1)
    let δ : ℝ := min 1 (ε / (L * M + 1))
    refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun {v} hv => ?_⟩
    have hv_dist : ‖v - u‖ < δ := by simpa [dist_eq_norm] using hv
    have hv1 : ‖v - u‖ < 1 := lt_of_lt_of_le hv_dist (min_le_left _ _)
    have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
      have htri : ‖(v - u) + u‖ ≤ ‖v - u‖ + ‖u‖ := norm_add_le (v - u) u
      rw [sub_add_cancel] at htri
      linarith
    have hdiff_pt : ∀ p : ℝ × ℝ, |‖F v p‖ ^ 2 - ‖F u p‖ ^ 2| ≤ L * M * ‖v - u‖ := by
      intro p
      have hFvu : ‖F v p - F u p‖ ≤ L * ‖v - u‖ := by
        have hsub : F v p - F u p = ∑ q : S, (v q - u q) * sineMode q.1.1 q.1.2 p := by
          simp only [F, ← Finset.sum_sub_distrib, sub_mul]
        rw [hsub]
        calc ‖∑ q : S, (v q - u q) * sineMode q.1.1 q.1.2 p‖
            ≤ ∑ q : S, ‖(v q - u q) * sineMode q.1.1 q.1.2 p‖ := norm_sum_le _ _
          _ ≤ ∑ q : S, ‖v - u‖ * 2 := Finset.sum_le_sum fun q _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm (v - u) q) (norm_sineMode_le _ _ _)
              (norm_nonneg _) (norm_nonneg _)
          _ = 2 * N * ‖v - u‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ L * ‖v - u‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              dsimp [L]; linarith
      have hFu : ‖F u p‖ ≤ L * (‖u‖ + 1) := by
        calc ‖F u p‖ ≤ ∑ q : S, ‖u q * sineMode q.1.1 q.1.2 p‖ := norm_sum_le _ _
          _ ≤ ∑ _q : S, ‖u‖ * 2 := Finset.sum_le_sum fun q _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm u q) (norm_sineMode_le _ _ _)
              (norm_nonneg _) (norm_nonneg _)
          _ = 2 * N * ‖u‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ L * (‖u‖ + 1) := by
              have hN0 : 0 ≤ N := Nat.cast_nonneg _
              nlinarith [norm_nonneg u]
      have hFv : ‖F v p‖ ≤ L * (‖u‖ + 1) := by
        calc ‖F v p‖ ≤ ∑ q : S, ‖v q * sineMode q.1.1 q.1.2 p‖ := norm_sum_le _ _
          _ ≤ ∑ _q : S, ‖v‖ * 2 := Finset.sum_le_sum fun q _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm v q) (norm_sineMode_le _ _ _)
              (norm_nonneg _) (norm_nonneg _)
          _ = 2 * N * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ L * (‖u‖ + 1) := by
              have hN0 : 0 ≤ N := Nat.cast_nonneg _
              nlinarith [norm_nonneg v]
      have hsq : |‖F v p‖ ^ 2 - ‖F u p‖ ^ 2| = |‖F v p‖ - ‖F u p‖| * (‖F v p‖ + ‖F u p‖) := by
        have hsq_eq : ‖F v p‖ ^ 2 - ‖F u p‖ ^ 2 = (‖F v p‖ - ‖F u p‖) * (‖F v p‖ + ‖F u p‖) := by
          ring
        rw [hsq_eq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc |‖F v p‖ ^ 2 - ‖F u p‖ ^ 2|
          = |‖F v p‖ - ‖F u p‖| * (‖F v p‖ + ‖F u p‖) := hsq
        _ ≤ ‖F v p - F u p‖ * (‖F v p‖ + ‖F u p‖) :=
            mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (L * ‖v - u‖) * M := by
            refine mul_le_mul hFvu ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
            dsimp [M]; linarith
        _ = L * M * ‖v - u‖ := by ring
    have hV_real : volume.real V ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hV_fin
    have hdiff_int : |E_fun v - E_fun u| ≤ L * M * ‖v - u‖ := by
      dsimp [E_fun]
      rw [← integral_sub (hF_int v) (hF_int u)]
      calc |∫ p in V, (‖F v p‖ ^ 2 - ‖F u p‖ ^ 2)|
          ≤ ∫ p in V, |‖F v p‖ ^ 2 - ‖F u p‖ ^ 2| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun p => ‖F v p‖ ^ 2 - ‖F u p‖ ^ 2)
        _ ≤ ∫ _p in V, (L * M * ‖v - u‖) := by
            refine setIntegral_mono_on ((hF_int v).sub (hF_int u)).abs
              (integrableOn_const hV_lt_top.ne) hV_meas fun p _ => hdiff_pt p
        _ = volume.real V * (L * M * ‖v - u‖) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (L * M * ‖v - u‖) :=
            mul_le_mul_of_nonneg_right hV_real (by positivity)
        _ = L * M * ‖v - u‖ := one_mul _
    have hv2 : ‖v - u‖ < ε / (L * M + 1) := lt_of_lt_of_le hv_dist (min_le_right _ _)
    have hLM_pos : 0 < L * M + 1 := by positivity
    have hlt_eps : L * M * ‖v - u‖ < ε := by
      have h1 : L * M * ‖v - u‖ ≤ (L * M + 1) * ‖v - u‖ := by
        nlinarith [norm_nonneg (v - u)]
      have h2 : (L * M + 1) * ‖v - u‖ < (L * M + 1) * (ε / (L * M + 1)) :=
        mul_lt_mul_of_pos_left hv2 hLM_pos
      rw [mul_div_cancel₀ _ hLM_pos.ne'] at h2
      linarith
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hdiff_int hlt_eps
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hK_compact.exists_isMinOn hK_ne hE_cont.continuousOn
  have hE_nonneg : 0 ≤ E_fun v₀ := setIntegral_nonneg hV_meas fun p _ => sq_nonneg _
  have hE_pos : 0 < E_fun v₀ := by
    by_contra hnot
    have hE0 : E_fun v₀ = 0 := le_antisymm (not_lt.mp hnot) hE_nonneg
    let U : Set (ℝ × ℝ) := Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hU0 : (∫ p in U, ‖F v₀ p‖ ^ 2) = 0 := by
      have h1 : 0 ≤ ∫ p in U, ‖F v₀ p‖ ^ 2 :=
        setIntegral_nonneg hU_open.measurableSet fun p _ => sq_nonneg _
      have h2 : (∫ p in U, ‖F v₀ p‖ ^ 2) ≤ E_fun v₀ :=
        setIntegral_mono_set (hF_int v₀) (ae_of_all _ fun p => sq_nonneg _)
          (Filter.Eventually.of_forall fun p hp => hV_sub hp)
      linarith
    have hU_int : IntegrableOn (fun p => ‖F v₀ p‖ ^ 2) U :=
      (hF_int v₀).mono_set hV_sub
    have hU_ae : (fun p => ‖F v₀ p‖ ^ 2) =ᵐ[volume.restrict U] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hU_int).mp hU0
    have hU_all : Set.EqOn (fun p => ‖F v₀ p‖ ^ 2) 0 U :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hU_ae hU_open
        ((hF_cont v₀).norm.pow 2).continuousOn continuousOn_const
    have hf_zero : ∀ p ∈ U, F v₀ p = 0 := fun p hp => by
      have hp0 : ‖F v₀ p‖ ^ 2 = 0 := hU_all hp
      have hnorm0 : ‖F v₀ p‖ = 0 := sq_eq_zero_iff.mp hp0
      exact norm_eq_zero.mp hnorm0
    have hvan_re : ∀ x ∈ Set.Ioo a₁ b₁, ∀ y ∈ Set.Ioo a₂ b₂,
        (∑ q : S, (v₀ q).re * Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
          Real.sin (Real.pi * (q.1.2 : ℝ) * y)) = 0 := by
      intro x hx y hy
      have hxy : F v₀ (x, y) = 0 := hf_zero (x, y) ⟨hx, hy⟩
      have hre : (F v₀ (x, y)).re = 0 := by rw [hxy, Complex.zero_re]
      have hrewrite : (F v₀ (x, y)).re = 2 * ∑ q : S,
          (v₀ q).re * Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
            Real.sin (Real.pi * (q.1.2 : ℝ) * y) := by
        dsimp [F, sineMode]
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [show v₀ q * ((2 : ℂ) * ((Real.sin (Real.pi * (q.1.1 : ℝ) * x) : ℂ) *
            (Real.sin (Real.pi * (q.1.2 : ℝ) * y) : ℂ))) =
            v₀ q * ((2 * (Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
              Real.sin (Real.pi * (q.1.2 : ℝ) * y)) : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    have hvan_im : ∀ x ∈ Set.Ioo a₁ b₁, ∀ y ∈ Set.Ioo a₂ b₂,
        (∑ q : S, (v₀ q).im * Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
          Real.sin (Real.pi * (q.1.2 : ℝ) * y)) = 0 := by
      intro x hx y hy
      have hxy : F v₀ (x, y) = 0 := hf_zero (x, y) ⟨hx, hy⟩
      have him : (F v₀ (x, y)).im = 0 := by rw [hxy, Complex.zero_im]
      have hrewrite : (F v₀ (x, y)).im = 2 * ∑ q : S,
          (v₀ q).im * Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
            Real.sin (Real.pi * (q.1.2 : ℝ) * y) := by
        dsimp [F, sineMode]
        rw [Complex.im_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [show v₀ q * ((2 : ℂ) * ((Real.sin (Real.pi * (q.1.1 : ℝ) * x) : ℂ) *
            (Real.sin (Real.pi * (q.1.2 : ℝ) * y) : ℂ))) =
            v₀ q * ((2 * (Real.sin (Real.pi * (q.1.1 : ℝ) * x) *
              Real.sin (Real.pi * (q.1.2 : ℝ) * y)) : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    have hre0 := real_sine_coeff_zero_of_vanish hab₁ hab₂ (fun q => (v₀ q).re) hvan_re
    have him0 := real_sine_coeff_zero_of_vanish hab₁ hab₂ (fun q => (v₀ q).im) hvan_im
    have hv0_zero : ∀ q : S, v₀ q = 0 := fun q => Complex.ext (hre0 q) (him0 q)
    have hsum0 : (∑ q : S, ‖v₀ q‖ ^ 2) = 0 := by simp [hv0_zero]
    rw [hv₀_mem] at hsum0
    norm_num at hsum0
  refine ⟨E_fun v₀, hE_pos, fun c hc => ?_⟩
  let vc : S → ℂ := fun q => c q.1
  have hvc_mem : vc ∈ K_set := by
    show (∑ q : S, ‖c q.1‖ ^ 2) = 1
    calc ∑ q : S, ‖c q.1‖ ^ 2 = ∑ q ∈ S.attach, ‖c q.1‖ ^ 2 := rfl
      _ = ∑ p ∈ S, ‖c p‖ ^ 2 := Finset.sum_attach S (fun p => ‖c p‖ ^ 2)
      _ = 1 := hc
  have hmin := hv₀_min hvc_mem
  have hF_eq : (fun p : ℝ × ℝ => ‖F vc p‖ ^ 2) =
      fun p : ℝ × ℝ => ‖∑ q ∈ S, c q * sineMode q.1 q.2 p‖ ^ 2 := by
    ext p
    dsimp [F, vc]
    rw [Finset.sum_attach S (fun q => c q * sineMode q.1 q.2 p)]
  simpa [E_fun, hF_eq] using hmin

private lemma small_eigenvalue_lower {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    {V : Set (ℝ × ℝ)} (hV_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ V)
    (hV_sq : V ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hV_meas : MeasurableSet V) (R : ℕ) :
    ∃ c_R : ℝ, 0 < c_R ∧
      ∀ c : ℕ+ × ℕ+ → ℂ,
        (∑ p ∈ circleModes R, ‖c p‖ ^ 2) = 1 →
        c_R ≤ ∫ p in V, ‖∑ q ∈ circleModes R, c q * sineMode q.1 q.2 p‖ ^ 2 :=
  small_eigenvalue_lower_finset ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hV_sub hV_sq hV_meas (circleModes R)

private lemma small_eigenvalues_uniform_lower {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < 1)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < 1)
    {V : Set (ℝ × ℝ)} (hV_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ V)
    (hV_sq : V ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (hV_meas : MeasurableSet V) (R₀ : ℕ) :
    ∃ c_small : ℝ, 0 < c_small ∧
      ∀ R : ℕ, R < R₀ → ∀ c : ℕ+ × ℕ+ → ℂ,
        (∑ p ∈ circleModes R, ‖c p‖ ^ 2) = 1 →
        c_small ≤ ∫ p in V, ‖∑ q ∈ circleModes R, c q * sineMode q.1 q.2 p‖ ^ 2 := by
  classical
  by_cases hR0 : R₀ = 0
  · subst hR0
    exact ⟨1, one_pos, fun R hR => (Nat.not_lt_zero R hR).elim⟩
  have hsingle : ∀ R : ℕ, ∃ c_R : ℝ, 0 < c_R ∧
      ∀ c : ℕ+ × ℕ+ → ℂ,
        (∑ p ∈ circleModes R, ‖c p‖ ^ 2) = 1 →
        c_R ≤ ∫ p in V, ‖∑ q ∈ circleModes R, c q * sineMode q.1 q.2 p‖ ^ 2 :=
    fun R => small_eigenvalue_lower ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hV_sub hV_sq hV_meas R
  choose cR hcR_pos hcR using hsingle
  let rng : Finset ℕ := Finset.range R₀
  have hrng_ne : rng.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hR0)⟩
  let c_small : ℝ := rng.inf' hrng_ne cR
  have hc_small_pos : 0 < c_small :=
    (Finset.lt_inf'_iff hrng_ne).mpr fun R _ => hcR_pos R
  refine ⟨c_small, hc_small_pos, fun R hR c hc => ?_⟩
  have hle1 : c_small ≤ cR R := Finset.inf'_le cR (Finset.mem_range.mpr hR)
  exact le_trans hle1 (hcR R c hc)

end SmallEigenvalues

private lemma observability :
    ∀ (V : Set (ℝ × ℝ)), IsOpen V → V.Nonempty → V ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 →
      ∃ c : ℝ, 0 < c ∧
        ∀ (u : ℝ × ℝ → ℂ) (lam : ℂ),
          ContDiffOn ℝ 2 u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
          (∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
            p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → u p = 0) →
          (∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            -(deriv (fun x : ℝ => deriv (fun t : ℝ => u (t, p.2)) x) p.1 +
              deriv (fun y : ℝ => deriv (fun t : ℝ => u (p.1, t)) y) p.2) = lam * u p) →
          (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖u p‖ ^ 2) = 1 →
          c ≤ ∫ p in V, ‖u p‖ ^ 2 := by
  intro V hV_open hV_ne hV_sq
  obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hV_ne
  have hp₀_sq : (x₀, y₀) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := hV_sq hp₀
  have hx₀_0 : 0 < x₀ := hp₀_sq.1.1
  have hx₀_1 : x₀ < 1 := hp₀_sq.1.2
  have hy₀_0 : 0 < y₀ := hp₀_sq.2.1
  have hy₀_1 : y₀ < 1 := hp₀_sq.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (x₀, y₀) hp₀
  let r : ℝ := (1 / 2 : ℝ) * min ε (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀)))
  have hr_pos : 0 < r := by
    have hm1 : 0 < min x₀ (1 - x₀) := lt_min hx₀_0 (sub_pos.mpr hx₀_1)
    have hm2 : 0 < min y₀ (1 - y₀) := lt_min hy₀_0 (sub_pos.mpr hy₀_1)
    have hm : 0 < min ε (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀))) :=
      lt_min hε (lt_min hm1 hm2)
    positivity
  have hr_le_eps : r ≤ ε := by
    have hmin : min ε (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀))) ≤ ε := min_le_left _ _
    dsimp [r]; linarith
  have hr_le_x0 : r ≤ (1 / 2 : ℝ) * x₀ := by
    have h1 : min ε (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀))) ≤ x₀ :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    dsimp [r]; linarith
  have hr_le_x1 : r ≤ (1 / 2 : ℝ) * (1 - x₀) := by
    have h1 : min ε (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀))) ≤ 1 - x₀ :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    dsimp [r]; linarith
  have hr_le_y0 : r ≤ (1 / 2 : ℝ) * y₀ := by
    have h1 : min ε (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀))) ≤ y₀ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp [r]; linarith
  have hr_le_y1 : r ≤ (1 / 2 : ℝ) * (1 - y₀) := by
    have h1 : min ε (min (min x₀ (1 - x₀)) (min y₀ (1 - y₀))) ≤ 1 - y₀ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    dsimp [r]; linarith
  let a₁ : ℝ := x₀ - r
  let b₁ : ℝ := x₀ + r
  let a₂ : ℝ := y₀ - r
  let b₂ : ℝ := y₀ + r
  have ha₁ : 0 < a₁ := by dsimp [a₁]; linarith
  have hab₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁ : b₁ < 1 := by dsimp [b₁]; linarith
  have ha₂ : 0 < a₂ := by dsimp [a₂]; linarith
  have hab₂ : a₂ < b₂ := by dsimp [a₂, b₂]; linarith
  have hb₂ : b₂ < 1 := by dsimp [b₂]; linarith
  have hBox : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ V := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  obtain ⟨R₀, c_large, hc_large_pos, hc_large⟩ :=
    circle_cluster_gram_lower ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hBox hV_sq hV_meas
  obtain ⟨c_small, hc_small_pos, hc_small⟩ :=
    small_eigenvalues_uniform_lower ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ hBox hV_sq hV_meas R₀
  refine ⟨min c_small c_large, lt_min hc_small_pos hc_large_pos, ?_⟩
  intro u lam hu_cont hu_bdry hu_pde hu_norm
  obtain ⟨R, _, hc_sum, hu_ae⟩ := eigenmode_decomposition hu_cont hu_bdry hu_pde hu_norm
  have hu_ae_V : ∀ᵐ p ∂(volume.restrict V),
      ‖u p‖ ^ 2 = ‖∑ q ∈ circleModes R, sineCoeff2D u q.1 q.2 * sineMode q.1 q.2 p‖ ^ 2 := by
    have hsub := Measure.restrict_mono hV_sq (le_refl volume)
    have hu_ae_V' : ∀ᵐ p ∂(volume.restrict V),
        u p = ∑ q ∈ circleModes R, sineCoeff2D u q.1 q.2 * sineMode q.1 q.2 p :=
      ae_mono hsub hu_ae
    refine hu_ae_V'.mono fun p hp => by rw [hp]
  have hint_eq : (∫ p in V, ‖u p‖ ^ 2) =
      ∫ p in V, ‖∑ q ∈ circleModes R, sineCoeff2D u q.1 q.2 * sineMode q.1 q.2 p‖ ^ 2 :=
    integral_congr_ae hu_ae_V
  rw [hint_eq]
  by_cases hR : R₀ ≤ R
  · exact le_trans (min_le_right _ _) (hc_large R hR _ hc_sum)
  · exact le_trans (min_le_left _ _) (hc_small R (lt_of_not_ge hR) _ hc_sum)

end OMA.P61032

theorem OMA.solution : type_of% @OMA.S_mo_61032.main :=
  OMA.P61032.observability


