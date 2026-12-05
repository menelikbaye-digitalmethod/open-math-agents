import OMAStatements.S_mo_391284

/-!
# Proof for MathOverflow 391284: Characterizing the Dual Space `BV*`

Proves all four parts of `OMA.S_mo_391284.main`:
1. Exact 1D Phuc–Torres & Williams–Ziemer characterizations + the smooth decaying oscillatory
   witness `oscDensity x = cos x / √(1 + x²)` with infinite total variation and bounded primitive.
2. General `d`-dimensional Phuc–Torres sufficiency (`div F ∈ BV(ℝ^d)*`) and exact axis-aligned
   box-perimeter bound via `Measure.pi` Fubini and 1D integration by parts / FTC.
3. General `d`-dimensional Williams–Ziemer necessity (`μ(B₂(x, r)) ≤ μ([x-r, x+r]^d) ≤ C_d K r^{d-1}`)
   via explicit `C^1_c` cubic-Hermite product cutoffs.
4. Exact discrete coarea formula and exact three-way discrete Phuc–Torres equivalence on arbitrary
   finite simple graphs via layer-cake decomposition and geometric Hahn–Banach separation.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OMA.P_mo_391284

open OMA.S_mo_391284

/-! ### Section 0: Smooth Cubic Hermite Ramp and 1D Plateau Cutoff -/

private noncomputable def hermiteRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

private noncomputable def hermiteRampDeriv (t : ℝ) : ℝ :=
  max 0 (6 * t * (1 - t))

private lemma hermiteRamp_zero_of_le {t : ℝ} (ht : t ≤ 0) : hermiteRamp t = 0 := by
  simp [hermiteRamp, ht]

private lemma hermiteRamp_one_of_ge {t : ℝ} (ht : 1 ≤ t) : hermiteRamp t = 1 := by
  unfold hermiteRamp
  rw [if_neg (by linarith), if_neg (by linarith)]

private lemma hermiteRamp_bounds (t : ℝ) : 0 ≤ hermiteRamp t ∧ hermiteRamp t ≤ 1 := by
  unfold hermiteRamp
  split_ifs with h0 h1
  · exact ⟨le_refl 0, zero_le_one⟩
  · push Not at h0
    constructor
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg (1 - t)]
  · exact ⟨zero_le_one, le_refl 1⟩

private lemma hermiteRampDeriv_nonneg (t : ℝ) : 0 ≤ hermiteRampDeriv t :=
  le_max_left 0 _

private lemma hermiteRampDeriv_zero_of_le {t : ℝ} (ht : t ≤ 0) : hermiteRampDeriv t = 0 := by
  unfold hermiteRampDeriv
  exact max_eq_left (by nlinarith)

private lemma hermiteRampDeriv_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : hermiteRampDeriv t = 0 := by
  unfold hermiteRampDeriv
  exact max_eq_left (by nlinarith)

private lemma hermiteRampDeriv_mid {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hermiteRampDeriv t = 6 * t * (1 - t) := by
  unfold hermiteRampDeriv
  exact max_eq_right (by nlinarith)

private lemma continuous_hermiteRampDeriv : Continuous hermiteRampDeriv := by
  unfold hermiteRampDeriv
  fun_prop

private lemma hasDerivAt_hermiteRamp (t : ℝ) :
    HasDerivAt hermiteRamp (hermiteRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [hermiteRampDeriv_zero_of_le ht0.le]
    have hEq : hermiteRamp =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact hermiteRamp_zero_of_le (Set.mem_Iio.mp hs).le
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [hermiteRampDeriv_zero_of_le (le_refl 0)]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : hermiteRamp 0 = 0 := hermiteRamp_zero_of_le (le_refl 0)
    have htend : Tendsto (fun s : ℝ => 3 * |s|) (𝓝[≠] 0) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => 3 * |s|) (𝓝 0) (𝓝 (3 * |(0 : ℝ)|)) :=
        ((continuous_const_mul (3 : ℝ)).comp continuous_abs).continuousAt.tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1))] with s hs0 hs1
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs0
    simp only [Set.mem_Ioo] at hs1
    rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases hsp : s ≤ 0
    · rw [hermiteRamp_zero_of_le hsp, abs_zero, mul_zero]
      positivity
    · push Not at hsp
      have hval : hermiteRamp s = 3 * s ^ 2 - 2 * s ^ 3 := by
        unfold hermiteRamp
        rw [if_neg (by linarith), if_pos hs1.2]
      rw [hval, abs_of_pos hsp, abs_of_nonneg (by nlinarith [sq_nonneg s])]
      have hmul : s⁻¹ * (3 * s ^ 2 - 2 * s ^ 3) = 3 * s - 2 * s ^ 2 := by field_simp
      rw [hmul]
      nlinarith [sq_nonneg s]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [hermiteRampDeriv_mid ht0.le ht1.le]
      have hEq : hermiteRamp =ᶠ[𝓝 t] fun s => 3 * s ^ 2 - 2 * s ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        unfold hermiteRamp
        rw [if_neg (by linarith [hs.1]), if_pos hs.2]
      have hd : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (3 * (2 * t ^ 1)) t :=
          (hasDerivAt_pow 2 t).const_mul 3
        have h2 : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (2 * (3 * t ^ 2)) t :=
          (hasDerivAt_pow 3 t).const_mul 2
        have hsub : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3)
            (3 * (2 * t ^ 1) - 2 * (3 * t ^ 2)) t := h1.sub h2
        have hval : 3 * (2 * t ^ 1) - 2 * (3 * t ^ 2) = 6 * t * (1 - t) := by ring
        rwa [hval] at hsub
      exact hd.congr_of_eventuallyEq hEq
    · rw [hermiteRampDeriv_zero_of_ge (le_refl 1)]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : hermiteRamp 1 = 1 := hermiteRamp_one_of_ge (le_refl 1)
      have htend : Tendsto (fun s : ℝ => 3 * |s|) (𝓝[≠] 0) (𝓝 0) := by
        have h : Tendsto (fun s : ℝ => 3 * |s|) (𝓝 0) (𝓝 (3 * |(0 : ℝ)|)) :=
          ((continuous_const_mul (3 : ℝ)).comp continuous_abs).continuousAt.tendsto
        simpa using h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ htend
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1))] with s hs0 hs1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs0
      simp only [Set.mem_Ioo] at hs1
      rw [h1, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hsp : 0 ≤ s
      · rw [hermiteRamp_one_of_ge (by linarith), sub_self, abs_zero, mul_zero]
        positivity
      · push Not at hsp
        have hval : hermiteRamp (1 + s) = 3 * (1 + s) ^ 2 - 2 * (1 + s) ^ 3 := by
          unfold hermiteRamp
          rw [if_neg (by linarith [hs1.1]), if_pos (by linarith)]
        rw [hval]
        have hdiff : 3 * (1 + s) ^ 2 - 2 * (1 + s) ^ 3 - 1 = -(s ^ 2 * (3 + 2 * s)) := by ring
        rw [hdiff, abs_neg, abs_of_neg hsp, abs_of_nonneg (by nlinarith [sq_nonneg s, hs1.1])]
        have hmul : (-s)⁻¹ * (s ^ 2 * (3 + 2 * s)) = (-s) * (3 + 2 * s) := by field_simp
        rw [hmul]
        nlinarith [sq_nonneg s]
    · rw [hermiteRampDeriv_zero_of_ge ht1.le]
      have hEq : hermiteRamp =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        exact hermiteRamp_one_of_ge (Set.mem_Ioi.mp hs).le
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq

private lemma contDiff_hermiteRamp : ContDiff ℝ 1 hermiteRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_hermiteRamp x).differentiableAt, ?_⟩
  have hderiv : deriv hermiteRamp = hermiteRampDeriv :=
    funext fun x => (hasDerivAt_hermiteRamp x).deriv
  rw [hderiv]
  exact continuous_hermiteRampDeriv

private lemma integral_compact_eq_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    Integrable f ∧ ∫ x : ℝ, f x = ∫ x in a..b, f x := by
  have hcs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => by by_contra h; exact hx (hsupp x h))
  have hint : Integrable f := hf.integrable_of_hasCompactSupport hcs
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hsupp x hx

/-- Explicit `C^1_c(ℝ)` plateau cutoff equal to `1` on `[a, b]` and supported in `[a - δ, b + δ]`. -/
private noncomputable def plateau1D (a b δ x : ℝ) : ℝ :=
  hermiteRamp ((x - (a - δ)) / δ) - hermiteRamp ((x - b) / δ)

private lemma plateau1D_eq_zero_of_not_mem' {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hx : x ∉ Set.Icc (a - δ) (b + δ)) : plateau1D a b δ x = 0 := by
  unfold plateau1D
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · rw [hermiteRamp_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
      hermiteRamp_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), sub_self]
  · rw [hermiteRamp_one_of_ge ((one_le_div hδ).mpr (by linarith)),
      hermiteRamp_one_of_ge ((one_le_div hδ).mpr (by linarith)), sub_self]

private lemma plateau1D_eq_one {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Set.Icc a b) :
    plateau1D a b δ x = 1 := by
  unfold plateau1D
  rw [hermiteRamp_one_of_ge ((one_le_div hδ).mpr (by linarith [hx.1])),
    hermiteRamp_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ.le), sub_zero]

private lemma plateau1D_bounds {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ plateau1D a b δ x ∧ plateau1D a b δ x ≤ 1 := by
  unfold plateau1D
  have hA := hermiteRamp_bounds ((x - (a - δ)) / δ)
  have hB := hermiteRamp_bounds ((x - b) / δ)
  by_cases hxb : x ≤ b
  · have hB0 : hermiteRamp ((x - b) / δ) = 0 :=
      hermiteRamp_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [hB0, sub_zero]
    exact hA
  · push Not at hxb
    have hA1 : hermiteRamp ((x - (a - δ)) / δ) = 1 :=
      hermiteRamp_one_of_ge ((one_le_div hδ).mpr (by linarith))
    rw [hA1]
    constructor <;> linarith

private lemma hasDerivAt_plateau1D {a b δ : ℝ} (x : ℝ) :
    HasDerivAt (plateau1D a b δ)
      (hermiteRampDeriv ((x - (a - δ)) / δ) * δ⁻¹ - hermiteRampDeriv ((x - b) / δ) * δ⁻¹) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t - (a - δ)) / δ) (1 / δ) x :=
    ((hasDerivAt_id x).sub_const (a - δ)).div_const δ
  have h2 : HasDerivAt (fun t : ℝ => (t - b) / δ) (1 / δ) x :=
    ((hasDerivAt_id x).sub_const b).div_const δ
  have hc1 := (hasDerivAt_hermiteRamp ((x - (a - δ)) / δ)).comp x h1
  have hc2 := (hasDerivAt_hermiteRamp ((x - b) / δ)).comp x h2
  have hsub : HasDerivAt (plateau1D a b δ)
      (hermiteRampDeriv ((x - (a - δ)) / δ) * (1 / δ) - hermiteRampDeriv ((x - b) / δ) * (1 / δ)) x :=
    hc1.sub hc2
  simpa [one_div] using hsub

private lemma isC1Compact1D_plateau1D {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    IsC1Compact1D (plateau1D a b δ) := by
  refine ⟨?_, ?_⟩
  · unfold plateau1D
    have h1 : ContDiff ℝ 1 (fun x : ℝ => (x - (a - δ)) / δ) :=
      (contDiff_id.sub contDiff_const).div_const δ
    have h2 : ContDiff ℝ 1 (fun x : ℝ => (x - b) / δ) :=
      (contDiff_id.sub contDiff_const).div_const δ
    exact (contDiff_hermiteRamp.comp h1).sub (contDiff_hermiteRamp.comp h2)
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => by
      by_contra h
      exact hx (plateau1D_eq_zero_of_not_mem' hab hδ h)

private lemma integral_abs_deriv_plateau1D {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∫ x : ℝ, |deriv (plateau1D a b δ) x| = 2 := by
  have hderiv : ∀ x, deriv (plateau1D a b δ) x =
      hermiteRampDeriv ((x - (a - δ)) / δ) * δ⁻¹ - hermiteRampDeriv ((x - b) / δ) * δ⁻¹ :=
    fun x => (hasDerivAt_plateau1D x).deriv
  have hcont : Continuous (fun x => |deriv (plateau1D a b δ) x|) := by
    have : (fun x => |deriv (plateau1D a b δ) x|) = fun x =>
        |hermiteRampDeriv ((x - (a - δ)) / δ) * δ⁻¹ - hermiteRampDeriv ((x - b) / δ) * δ⁻¹| :=
      funext fun x => by rw [hderiv]
    rw [this]
    exact ((continuous_hermiteRampDeriv.comp ((continuous_id.sub continuous_const).div_const δ)).mul
      continuous_const |>.sub
      ((continuous_hermiteRampDeriv.comp ((continuous_id.sub continuous_const).div_const δ)).mul
      continuous_const)).abs
  have hsupp : ∀ x, x ∉ Set.Icc (a - δ) (b + δ) → |deriv (plateau1D a b δ) x| = 0 := by
    intro x hx
    rw [hderiv]
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · rw [hermiteRampDeriv_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
        hermiteRampDeriv_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
      simp
    · rw [hermiteRampDeriv_zero_of_ge ((one_le_div hδ).mpr (by linarith)),
        hermiteRampDeriv_zero_of_ge ((one_le_div hδ).mpr (by linarith))]
      simp
  rw [(integral_compact_eq_interval (by linarith) hcont hsupp).2]
  have hint_all : ∀ s t : ℝ, IntervalIntegrable (fun x => |deriv (plateau1D a b δ) x|) volume s t :=
    fun s t => hcont.intervalIntegrable s t
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (a - δ) a) (hint_all a (b + δ)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_all a b) (hint_all b (b + δ))]
  have hI1 : ∫ x in (a - δ)..a, |deriv (plateau1D a b δ) x| = 1 := by
    have hEq : Set.EqOn (fun x => |deriv (plateau1D a b δ) x|)
        (fun x => hermiteRampDeriv ((x - (a - δ)) / δ) * δ⁻¹) (Set.uIcc (a - δ) a) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only
      have hz : hermiteRampDeriv ((x - b) / δ) = 0 :=
        hermiteRampDeriv_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ.le)
      rw [hderiv, hz, zero_mul, sub_zero,
        abs_of_nonneg (mul_nonneg (hermiteRampDeriv_nonneg _) (inv_nonneg.mpr hδ.le))]
    rw [intervalIntegral.integral_congr hEq]
    have hcont1 : Continuous (fun x : ℝ => hermiteRampDeriv ((x - (a - δ)) / δ) * δ⁻¹) :=
      (continuous_hermiteRampDeriv.comp ((continuous_id.sub continuous_const).div_const δ)).mul
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => hermiteRamp ((x - (a - δ)) / δ))
      (f' := fun x => hermiteRampDeriv ((x - (a - δ)) / δ) * δ⁻¹)
      (fun x _ => by
        have hlin : HasDerivAt (fun t : ℝ => (t - (a - δ)) / δ) (1 / δ) x :=
          ((hasDerivAt_id x).sub_const (a - δ)).div_const δ
        have hd := (hasDerivAt_hermiteRamp ((x - (a - δ)) / δ)).comp x hlin
        have hd' : HasDerivAt (fun t : ℝ => hermiteRamp ((t - (a - δ)) / δ))
            (hermiteRampDeriv ((x - (a - δ)) / δ) * (1 / δ)) x := hd
        simpa [one_div] using hd')
      (hcont1.intervalIntegrable (a - δ) a)
    rw [hftc]
    have h1 : (a - (a - δ)) / δ = 1 := by field_simp; ring
    have h0 : (a - δ - (a - δ)) / δ = 0 := by simp
    rw [h1, h0, hermiteRamp_one_of_ge (le_refl 1), hermiteRamp_zero_of_le (le_refl 0), sub_zero]
  have hI2 : ∫ x in a..b, |deriv (plateau1D a b δ) x| = 0 := by
    have hEq : Set.EqOn (fun x => |deriv (plateau1D a b δ) x|) (fun _ => 0) (Set.uIcc a b) := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      dsimp only
      rw [hderiv,
        hermiteRampDeriv_zero_of_ge ((one_le_div hδ).mpr (by linarith [hx.1])),
        hermiteRampDeriv_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ.le)]
      simp
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]
  have hI3 : ∫ x in b..(b + δ), |deriv (plateau1D a b δ) x| = 1 := by
    have hEq : Set.EqOn (fun x => |deriv (plateau1D a b δ) x|)
        (fun x => hermiteRampDeriv ((x - b) / δ) * δ⁻¹) (Set.uIcc b (b + δ)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only
      rw [hderiv,
        hermiteRampDeriv_zero_of_ge ((one_le_div hδ).mpr (by linarith [hx.1])),
        zero_mul, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (hermiteRampDeriv_nonneg _) (inv_nonneg.mpr hδ.le))]
    rw [intervalIntegral.integral_congr hEq]
    have hcont3 : Continuous (fun x : ℝ => hermiteRampDeriv ((x - b) / δ) * δ⁻¹) :=
      (continuous_hermiteRampDeriv.comp ((continuous_id.sub continuous_const).div_const δ)).mul
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => hermiteRamp ((x - b) / δ))
      (f' := fun x => hermiteRampDeriv ((x - b) / δ) * δ⁻¹)
      (fun x _ => by
        have hlin : HasDerivAt (fun t : ℝ => (t - b) / δ) (1 / δ) x :=
          ((hasDerivAt_id x).sub_const b).div_const δ
        have hd := (hasDerivAt_hermiteRamp ((x - b) / δ)).comp x hlin
        have hd' : HasDerivAt (fun t : ℝ => hermiteRamp ((t - b) / δ))
            (hermiteRampDeriv ((x - b) / δ) * (1 / δ)) x := hd
        simpa [one_div] using hd')
      (hcont3.intervalIntegrable b (b + δ))
    rw [hftc]
    have h1 : (b + δ - b) / δ = 1 := by field_simp; ring
    have h0 : (b - b) / δ = 0 := by simp
    rw [h1, h0, hermiteRamp_one_of_ge (le_refl 1), hermiteRamp_zero_of_le (le_refl 0), sub_zero]
  rw [hI1, hI2, hI3]
  norm_num

/-! ### Section 1: Part 1 — Exact 1D Phuc–Torres, Williams–Ziemer, and Smooth Oscillatory Witness -/

private lemma exists_radius_of_hasCompactSupport_1d {u : ℝ → ℝ} (hu : HasCompactSupport u) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, x ∉ Set.Ioo (-R) R → u x = 0 ∧ deriv u x = 0 := by
  obtain ⟨C, hC⟩ := hu.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun x hx => ?_⟩
  have hR : max C 0 < |x| := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with hle | hge
    · rw [abs_of_nonpos (by linarith [le_max_right C 0])]; linarith
    · rw [abs_of_nonneg (by linarith [le_max_right C 0])]; linarith
  have hnot_tsupp : x ∉ tsupport u := by
    intro hmem
    have hb := hC hmem
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith [le_max_left C 0]
  have hev : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
  refine ⟨hev.eq_of_nhds, ?_⟩
  simpa using hev.deriv_eq

private lemma ibp_1d {u G : ℝ → ℝ} (hu : IsC1Compact1D u) (hG : ContDiff ℝ 1 G) :
    ∫ x : ℝ, u x * deriv G x = -∫ x : ℝ, deriv u x * G x := by
  obtain ⟨R, hRpos, hR⟩ := exists_radius_of_hasCompactSupport_1d hu.2
  have hu_cont : Continuous u := hu.1.continuous
  have hdu_cont : Continuous (deriv u) := hu.1.continuous_deriv le_rfl
  have hG_cont : Continuous G := hG.continuous
  have hdG_cont : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hsupp1 : ∀ x, x ∉ Set.Icc (-R) R → u x * deriv G x = 0 := fun x hx => by
    have hnot : x ∉ Set.Ioo (-R) R := fun h => hx ⟨h.1.le, h.2.le⟩
    rw [(hR x hnot).1, zero_mul]
  have hsupp2 : ∀ x, x ∉ Set.Icc (-R) R → deriv u x * G x = 0 := fun x hx => by
    have hnot : x ∉ Set.Ioo (-R) R := fun h => hx ⟨h.1.le, h.2.le⟩
    rw [(hR x hnot).2, zero_mul]
  have hc1 : Continuous (fun x => u x * deriv G x) := hu_cont.mul hdG_cont
  have hc2 : Continuous (fun x => deriv u x * G x) := hdu_cont.mul hG_cont
  rw [(integral_compact_eq_interval (a := -R) (b := R) (by linarith) hc1 hsupp1).2,
    (integral_compact_eq_interval (a := -R) (b := R) (by linarith) hc2 hsupp2).2]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (v := G) (u' := deriv u) (v' := deriv G) (a := -R) (b := R)
    (fun x _ => (hu.1.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hG.differentiable (by simp) x).hasDerivAt)
    (hdu_cont.intervalIntegrable (-R) R)
    (hdG_cont.intervalIntegrable (-R) R)
  have huR : u R = 0 := (hR R (by simp)).1
  have huNR : u (-R) = 0 := (hR (-R) (by simp)).1
  rw [hibp, huR, huNR]
  ring

private lemma part1_phuc_torres_1d (ν : ℝ → ℝ) (M : ℝ) (hν : Continuous ν) (_hM : 0 ≤ M) :
    ((∀ u : ℝ → ℝ, IsC1Compact1D u →
        |∫ x : ℝ, u x * ν x| ≤ M * ∫ x : ℝ, |deriv u x|) ↔
      (∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M)) ∧
    ((∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M) ↔
      (∀ a b : ℝ, a ≤ b → |∫ x in a..b, ν x| ≤ 2 * M)) := by
  have hprim_deriv : ∀ x, HasDerivAt (prim1D ν) (ν x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hν.intervalIntegrable (μ := volume) 0 x)
      (hν.stronglyMeasurableAtFilter volume (𝓝 x)) hν.continuousAt
  have hprim_sub : ∀ a b, ∫ x in a..b, ν x = prim1D ν b - prim1D ν a := fun a b => by
    unfold prim1D
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hν.intervalIntegrable (μ := volume) 0 a) (hν.intervalIntegrable (μ := volume) a b)
    linarith
  have h2_to_1 : (∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M) →
      (∀ u : ℝ → ℝ, IsC1Compact1D u →
        |∫ x : ℝ, u x * ν x| ≤ M * ∫ x : ℝ, |deriv u x|) := by
    rintro ⟨c, hc⟩ u hu
    let G : ℝ → ℝ := fun x => prim1D ν x - c
    have hG_deriv : ∀ x, HasDerivAt G (ν x) x := fun x => (hprim_deriv x).sub_const c
    have hG_c1 : ContDiff ℝ 1 G := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x => (hG_deriv x).differentiableAt, ?_⟩
      have hd : deriv G = ν := funext fun x => (hG_deriv x).deriv
      rw [hd]; exact hν
    have hEq : (fun x => u x * ν x) = (fun x => u x * deriv G x) :=
      funext fun x => by rw [(hG_deriv x).deriv]
    rw [hEq, ibp_1d hu hG_c1, abs_neg]
    obtain ⟨R, hRpos, hR⟩ := exists_radius_of_hasCompactSupport_1d hu.2
    have hdu_cont : Continuous (deriv u) := hu.1.continuous_deriv le_rfl
    have hint_du : Integrable (fun x => |deriv u x|) :=
      (integral_compact_eq_interval (a := -R) (b := R) (by linarith)
        (by exact hdu_cont.abs : Continuous (fun x => |deriv u x|)) fun x hx => by
          rw [(hR x (fun h => hx ⟨h.1.le, h.2.le⟩)).2, abs_zero]).1
    have hint_prod : Integrable (fun x => deriv u x * G x) :=
      (integral_compact_eq_interval (a := -R) (b := R) (by linarith)
        (by exact hdu_cont.mul hG_c1.continuous : Continuous (fun x => deriv u x * G x)) fun x hx => by
          rw [(hR x (fun h => hx ⟨h.1.le, h.2.le⟩)).2, zero_mul]).1
    calc |∫ x : ℝ, deriv u x * G x|
        ≤ ∫ x : ℝ, |deriv u x * G x| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, M * |deriv u x| := by
          refine integral_mono hint_prod.abs (hint_du.const_mul M) fun x => ?_
          rw [abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)
      _ = M * ∫ x : ℝ, |deriv u x| := integral_const_mul M _
  have h2_to_3 : (∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M) →
      (∀ a b : ℝ, a ≤ b → |∫ x in a..b, ν x| ≤ 2 * M) := by
    rintro ⟨c, hc⟩ a b _
    rw [hprim_sub a b]
    have hsplit : prim1D ν b - prim1D ν a = (prim1D ν b - c) - (prim1D ν a - c) := by ring
    rw [hsplit]
    calc |(prim1D ν b - c) - (prim1D ν a - c)|
        ≤ |prim1D ν b - c| + |prim1D ν a - c| := abs_sub _ _
      _ ≤ M + M := add_le_add (hc b) (hc a)
      _ = 2 * M := by ring
  have h3_to_2 : (∀ a b : ℝ, a ≤ b → |∫ x in a..b, ν x| ≤ 2 * M) →
      (∃ c : ℝ, ∀ x : ℝ, |prim1D ν x - c| ≤ M) := by
    intro h3
    have hdiff : ∀ x y : ℝ, |prim1D ν x - prim1D ν y| ≤ 2 * M := by
      intro x y
      rcases le_total x y with hxy | hyx
      · rw [abs_sub_comm, ← hprim_sub x y]
        exact h3 x y hxy
      · rw [← hprim_sub y x]
        exact h3 y x hyx
    have hne : (Set.range (prim1D ν)).Nonempty := ⟨prim1D ν 0, 0, rfl⟩
    have hbddAbove : BddAbove (Set.range (prim1D ν)) :=
      ⟨prim1D ν 0 + 2 * M, by
        rintro _ ⟨x, rfl⟩
        linarith [(abs_le.mp (hdiff x 0)).2]⟩
    have hbddBelow : BddBelow (Set.range (prim1D ν)) :=
      ⟨prim1D ν 0 - 2 * M, by
        rintro _ ⟨x, rfl⟩
        linarith [(abs_le.mp (hdiff x 0)).1]⟩
    let s := sSup (Set.range (prim1D ν))
    let i := sInf (Set.range (prim1D ν))
    have hsi : s - i ≤ 2 * M := by
      have hs_le : ∀ y : ℝ, s ≤ prim1D ν y + 2 * M := fun y =>
        csSup_le hne (by
          rintro _ ⟨x, rfl⟩
          linarith [(abs_le.mp (hdiff x y)).2])
      have hle_i : s - 2 * M ≤ i :=
        le_csInf hne (by
          rintro _ ⟨y, rfl⟩
          linarith [hs_le y])
      linarith
    refine ⟨(s + i) / 2, fun x => ?_⟩
    have hx_le : prim1D ν x ≤ s := le_csSup hbddAbove ⟨x, rfl⟩
    have hi_le : i ≤ prim1D ν x := csInf_le hbddBelow ⟨x, rfl⟩
    rw [abs_le]
    constructor <;> linarith
  have h1_to_3 : (∀ u : ℝ → ℝ, IsC1Compact1D u →
        |∫ x : ℝ, u x * ν x| ≤ M * ∫ x : ℝ, |deriv u x|) →
      (∀ a b : ℝ, a ≤ b → |∫ x in a..b, ν x| ≤ 2 * M) := by
    intro h1 a b hab
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hν.continuousOn (s := Set.Icc (a - 1) (b + 1)))
    have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (ν a)) (hB a ⟨by linarith, by linarith⟩)
    have hbound : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |∫ x in a..b, ν x| ≤ 2 * M + 2 * B * δ := by
      intro δ hδ hδ1
      let u := plateau1D a b δ
      have hu : IsC1Compact1D u := isC1Compact1D_plateau1D hab hδ
      have hdu_int : ∫ x : ℝ, |deriv u x| = 2 := integral_abs_deriv_plateau1D hab hδ
      have hu_est : |∫ x : ℝ, u x * ν x| ≤ 2 * M := by
        have := h1 u hu
        rw [hdu_int] at this
        linarith
      have hsupp : ∀ x, x ∉ Set.Icc (a - δ) (b + δ) → u x * ν x = 0 := fun x hx => by
        dsimp only [u]
        rw [plateau1D_eq_zero_of_not_mem' hab hδ hx, zero_mul]
      have hcont_uν : Continuous (fun x => u x * ν x) := hu.1.continuous.mul hν
      have htot : ∫ x : ℝ, u x * ν x = ∫ x in (a - δ)..(b + δ), u x * ν x :=
        (integral_compact_eq_interval (a := a - δ) (b := b + δ) (by linarith) hcont_uν hsupp).2
      have hsplit : ∫ x in (a - δ)..(b + δ), u x * ν x =
          (∫ x in (a - δ)..a, u x * ν x) + (∫ x in a..b, ν x) +
          (∫ x in b..(b + δ), u x * ν x) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_uν.intervalIntegrable (a - δ) a) (hcont_uν.intervalIntegrable a (b + δ)),
          ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_uν.intervalIntegrable a b) (hcont_uν.intervalIntegrable b (b + δ))]
        have hmid : ∫ x in a..b, u x * ν x = ∫ x in a..b, ν x := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hab] at hx
          dsimp only [u]
          rw [plateau1D_eq_one hδ hx, one_mul]
        rw [hmid]
        ring
      have hleft : |∫ x in (a - δ)..a, u x * ν x| ≤ B * δ := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a - δ) (b := a)
          (C := B) (f := fun x => u x * ν x) fun x hx => by
            rw [Set.uIoc_of_le (by linarith)] at hx
            rw [Real.norm_eq_abs, abs_mul]
            have hub := plateau1D_bounds hab hδ x
            have hνx : |ν x| ≤ B := by
              simpa [Real.norm_eq_abs] using hB x ⟨by linarith [hx.1], by linarith [hx.2]⟩
            calc |u x| * |ν x| = u x * |ν x| := by rw [abs_of_nonneg hub.1]
              _ ≤ 1 * B := mul_le_mul hub.2 hνx (abs_nonneg _) zero_le_one
              _ = B := one_mul B
        simpa [Real.norm_eq_abs, abs_of_pos hδ] using hle
      have hright : |∫ x in b..(b + δ), u x * ν x| ≤ B * δ := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b + δ)
          (C := B) (f := fun x => u x * ν x) fun x hx => by
            rw [Set.uIoc_of_le (by linarith)] at hx
            rw [Real.norm_eq_abs, abs_mul]
            have hub := plateau1D_bounds hab hδ x
            have hνx : |ν x| ≤ B := by
              simpa [Real.norm_eq_abs] using hB x ⟨by linarith [hx.1], by linarith [hx.2]⟩
            calc |u x| * |ν x| = u x * |ν x| := by rw [abs_of_nonneg hub.1]
              _ ≤ 1 * B := mul_le_mul hub.2 hνx (abs_nonneg _) zero_le_one
              _ = B := one_mul B
        simpa [Real.norm_eq_abs, abs_of_pos hδ] using hle
      have hrearr : ∫ x in a..b, ν x =
          (∫ x : ℝ, u x * ν x) - (∫ x in (a - δ)..a, u x * ν x) -
          (∫ x in b..(b + δ), u x * ν x) := by
        linarith [htot, hsplit]
      rw [hrearr]
      calc |(∫ x : ℝ, u x * ν x) - (∫ x in (a - δ)..a, u x * ν x) -
              (∫ x in b..(b + δ), u x * ν x)|
          ≤ |(∫ x : ℝ, u x * ν x) - (∫ x in (a - δ)..a, u x * ν x)| +
            |∫ x in b..(b + δ), u x * ν x| := abs_sub _ _
        _ ≤ |∫ x : ℝ, u x * ν x| + |∫ x in (a - δ)..a, u x * ν x| +
            |∫ x in b..(b + δ), u x * ν x| := by
            linarith [abs_sub (∫ x : ℝ, u x * ν x) (∫ x in (a - δ)..a, u x * ν x)]
        _ ≤ 2 * M + B * δ + B * δ := by linarith
        _ = 2 * M + 2 * B * δ := by ring
    by_contra hgt
    push Not at hgt
    let ε := |∫ x in a..b, ν x| - 2 * M
    have hε : 0 < ε := by linarith
    let δ := min 1 (ε / (4 * (B + 1)))
    have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    have hδle1 : δ ≤ 1 := min_le_left _ _
    have hδle2 : δ ≤ ε / (4 * (B + 1)) := min_le_right _ _
    have hb := hbound δ hδpos hδle1
    have h2Bδ : 2 * B * δ ≤ ε / 2 := by
      have hmul : 2 * B * δ ≤ 2 * B * (ε / (4 * (B + 1))) :=
        mul_le_mul_of_nonneg_left hδle2 (by linarith)
      have hfrac : 2 * B * (ε / (4 * (B + 1))) ≤ ε / 2 := by
        have hpos : (0 : ℝ) < 4 * (B + 1) := by linarith
        rw [mul_div_assoc', div_le_div_iff₀ hpos zero_lt_two]
        nlinarith
      linarith
    linarith
  exact ⟨⟨fun h1 => h3_to_2 (h1_to_3 h1), h2_to_1⟩, ⟨h2_to_3, h3_to_2⟩⟩

private lemma part1_williams_ziemer_1d (μ : ℝ → ℝ) (M : ℝ) (hμ : Continuous μ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hM : 0 ≤ M) :
    ((∀ u : ℝ → ℝ, IsC1Compact1D u →
        |∫ x : ℝ, u x * μ x| ≤ M * ∫ x : ℝ, |deriv u x|) ↔
      (Integrable μ ∧ ∫ x : ℝ, μ x ≤ 2 * M)) := by
  have hpt := part1_phuc_torres_1d μ M hμ hM
  rw [hpt.1, hpt.2]
  constructor
  · intro hbox
    have hlint_n : ∀ n : ℕ, ∫⁻ x in Set.Ioc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (μ x) ≤
        ENNReal.ofReal (2 * M) := by
      intro n
      have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hint_n : IntegrableOn μ (Set.Ioc (-(n : ℝ)) (n : ℝ)) volume :=
        (hμ.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ hμ0)]
      apply ENNReal.ofReal_le_ofReal
      rw [← intervalIntegral.integral_of_le hle]
      have hnonneg : 0 ≤ ∫ x in (-(n : ℝ))..(n : ℝ), μ x :=
        intervalIntegral.integral_nonneg hle fun x _ => hμ0 x
      simpa [abs_of_nonneg hnonneg] using hbox (-(n : ℝ)) (n : ℝ) hle
    have hlint_all : ∫⁻ x : ℝ, ENNReal.ofReal (μ x) ≤ ENNReal.ofReal (2 * M) := by
      let f : ℕ → ℝ → ℝ≥0∞ := fun n => Set.indicator (Set.Ioc (-(n : ℝ)) (n : ℝ))
        (fun x => ENNReal.ofReal (μ x))
      have hmono : Monotone f := by
        intro m n hmn x
        dsimp only [f]
        by_cases hx : x ∈ Set.Ioc (-(m : ℝ)) (m : ℝ)
        · have hx' : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
            have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
      have hmeas : ∀ n, Measurable (f n) := fun n =>
        (ENNReal.continuous_ofReal.comp hμ).measurable.indicator measurableSet_Ioc
      have hsup : (fun x => ⨆ n, f n x) = fun x => ENNReal.ofReal (μ x) := by
        funext x
        apply le_antisymm
        · refine iSup_le fun n => ?_
          dsimp only [f]
          by_cases hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]; exact bot_le
        · obtain ⟨n, hn⟩ := exists_nat_gt |x|
          refine le_iSup_of_le n ?_
          dsimp only [f]
          have hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
            have := abs_lt.mp hn
            exact ⟨this.1, this.2.le⟩
          rw [Set.indicator_of_mem hx]
      rw [← hsup, lintegral_iSup hmeas hmono]
      refine iSup_le fun n => ?_
      have heq : ∫⁻ x, f n x = ∫⁻ x in Set.Ioc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (μ x) :=
        lintegral_indicator measurableSet_Ioc _
      rw [heq]
      exact hlint_n n
    have hfin : HasFiniteIntegral μ volume := by
      unfold HasFiniteIntegral
      have hEq : (fun x => ‖μ x‖ₑ) = fun x => ENNReal.ofReal (μ x) := by
        funext x
        rw [Real.enorm_eq_ofReal (hμ0 x)]
      rw [hEq]
      exact lt_of_le_of_lt hlint_all ENNReal.ofReal_lt_top
    have hint : Integrable μ := ⟨hμ.aestronglyMeasurable, hfin⟩
    refine ⟨hint, ?_⟩
    have hreal : ∫ x : ℝ, μ x = (∫⁻ x : ℝ, ENNReal.ofReal (μ x)).toReal := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hμ0),
        ENNReal.toReal_ofReal (integral_nonneg hμ0)]
    rw [hreal]
    calc (∫⁻ x : ℝ, ENNReal.ofReal (μ x)).toReal
        ≤ (ENNReal.ofReal (2 * M)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_all
      _ = 2 * M := ENNReal.toReal_ofReal (by linarith)
  · rintro ⟨hint, hle⟩ a b hab
    have hnonneg : 0 ≤ ∫ x in a..b, μ x := intervalIntegral.integral_nonneg hab fun x _ => hμ0 x
    rw [abs_of_nonneg hnonneg, intervalIntegral.integral_of_le hab]
    exact le_trans (setIntegral_le_integral hint (ae_of_all _ hμ0)) hle

private lemma part1_osc_density :
    ContDiff ℝ 1 oscDensity ∧
    ¬ Integrable (fun x : ℝ => |oscDensity x|) ∧
    (∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ B < ∫ x in (0 : ℝ)..R, |oscDensity x|) ∧
    (∀ x : ℝ, |prim1D oscDensity x| ≤ 2) ∧
    (∀ u : ℝ → ℝ, IsC1Compact1D u →
      |∫ x : ℝ, u x * oscDensity x| ≤ 2 * ∫ x : ℝ, |deriv u x|) ∧
    (∀ a b : ℝ, a ≤ b → |∫ x in a..b, oscDensity x| ≤ 4) := by
  have h1sq_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have hsqrt_pos : ∀ x : ℝ, 0 < Real.sqrt (1 + x ^ 2) := fun x => Real.sqrt_pos.mpr (h1sq_pos x)
  have hsqrt_ge1 : ∀ x : ℝ, 1 ≤ Real.sqrt (1 + x ^ 2) := fun x =>
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hc1 : ContDiff ℝ 1 oscDensity := by
    unfold oscDensity
    have hden : ContDiff ℝ 1 (fun x : ℝ => Real.sqrt (1 + x ^ 2)) :=
      (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => (h1sq_pos x).ne'
    exact Real.contDiff_cos.div hden fun x => (hsqrt_pos x).ne'
  have hcont : Continuous oscDensity := hc1.continuous
  have hprim_bound : ∀ x : ℝ, |prim1D oscDensity x| ≤ 2 := by
    have hnonneg_bound : ∀ x : ℝ, 0 ≤ x → |prim1D oscDensity x| ≤ 2 := by
      intro x hx
      let g : ℝ → ℝ := fun t => (Real.sqrt (1 + t ^ 2))⁻¹
      let g' : ℝ → ℝ := fun t => -(t / (Real.sqrt (1 + t ^ 2)) ^ 3)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
        intro t
        have hsq : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t).const_add 1
        have hrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2))
            (2 * t / (2 * Real.sqrt (1 + t ^ 2))) t :=
          hsq.sqrt (h1sq_pos t).ne'
        have hinv : HasDerivAt g (-(2 * t / (2 * Real.sqrt (1 + t ^ 2))) / (Real.sqrt (1 + t ^ 2)) ^ 2) t :=
          hrt.inv (hsqrt_pos t).ne'
        have hval : -(2 * t / (2 * Real.sqrt (1 + t ^ 2))) / (Real.sqrt (1 + t ^ 2)) ^ 2 = g' t := by
          dsimp only [g']
          have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (hsqrt_pos t).ne'
          field_simp
        rwa [hval] at hinv
      have hg'_cont : Continuous g' := by
        dsimp only [g']
        exact (continuous_id.div (((continuous_const.add (continuous_id.pow 2)).sqrt).pow 3)
          fun t => pow_ne_zero 3 (hsqrt_pos t).ne').neg
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := g) (v := Real.sin) (u' := g') (v' := Real.cos) (a := 0) (b := x)
        (fun t _ => hg_deriv t)
        (fun t _ => Real.hasDerivAt_sin t)
        (hg'_cont.intervalIntegrable 0 x)
        (Real.continuous_cos.intervalIntegrable 0 x)
      have hosc_eq : prim1D oscDensity x = ∫ t in (0 : ℝ)..x, g t * Real.cos t := by
        unfold prim1D oscDensity
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [g]
        ring
      rw [hosc_eq, hibp, Real.sin_zero, mul_zero, sub_zero]
      have hterm1 : |g x * Real.sin x| ≤ 1 := by
        rw [abs_mul]
        have hgx : |g x| ≤ 1 := by
          dsimp only [g]
          rw [abs_of_pos (inv_pos.mpr (hsqrt_pos x))]
          exact inv_le_one_of_one_le₀ (hsqrt_ge1 x)
        calc |g x| * |Real.sin x| ≤ 1 * 1 :=
              mul_le_mul hgx (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hterm2 : |∫ t in (0 : ℝ)..x, g' t * Real.sin t| ≤ 1 := by
        have h1 : |∫ t in (0 : ℝ)..x, g' t * Real.sin t| ≤
            ∫ t in (0 : ℝ)..x, |g' t * Real.sin t| :=
          intervalIntegral.abs_integral_le_integral_abs hx
        have h2 : ∫ t in (0 : ℝ)..x, |g' t * Real.sin t| ≤
            ∫ t in (0 : ℝ)..x, (-g' t) := by
          refine intervalIntegral.integral_mono_on hx
            ((hg'_cont.mul Real.continuous_sin).abs.intervalIntegrable 0 x)
            (hg'_cont.neg.intervalIntegrable 0 x) fun t ht => ?_
          rw [abs_mul]
          have hpos : 0 ≤ t / (Real.sqrt (1 + t ^ 2)) ^ 3 :=
            div_nonneg ht.1 (pow_nonneg (hsqrt_pos t).le 3)
          have hgt : |g' t| = -g' t := by
            dsimp only [g']
            rw [abs_neg, neg_neg, abs_of_nonneg hpos]
          rw [hgt]
          calc -g' t * |Real.sin t| ≤ -g' t * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by dsimp only [g']; linarith)
            _ = -g' t := mul_one _
        have hftc : ∫ t in (0 : ℝ)..x, (-g' t) = (-g x) - (-g 0) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => (hg_deriv t).neg) (hg'_cont.neg.intervalIntegrable 0 x)
        have hval : (-g x) - (-g 0) ≤ 1 := by
          dsimp only [g]
          have h0 : (Real.sqrt (1 + (0 : ℝ) ^ 2))⁻¹ = 1 := by simp
          rw [h0]
          linarith [inv_pos.mpr (hsqrt_pos x)]
        linarith
      calc |g x * Real.sin x - ∫ t in (0 : ℝ)..x, g' t * Real.sin t|
          ≤ |g x * Real.sin x| + |∫ t in (0 : ℝ)..x, g' t * Real.sin t| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hterm1 hterm2
        _ = 2 := by norm_num
    intro x
    rcases le_total 0 x with hx | hx
    · exact hnonneg_bound x hx
    · have hneg : prim1D oscDensity x = -prim1D oscDensity (-x) := by
        unfold prim1D
        have hcomp := intervalIntegral.integral_comp_neg oscDensity (a := 0) (b := -x)
        have heven : (fun t => oscDensity (-t)) = oscDensity := by
          funext t
          unfold oscDensity
          simp [Real.cos_neg]
        rw [heven, neg_zero, neg_neg] at hcomp
        rw [intervalIntegral.integral_symm x 0, hcomp]
      rw [hneg, abs_neg]
      exact hnonneg_bound (-x) (by linarith)
  have hpt := part1_phuc_torres_1d oscDensity 2 hcont (by norm_num)
  have hex_c : ∃ c : ℝ, ∀ x : ℝ, |prim1D oscDensity x - c| ≤ 2 :=
    ⟨0, fun x => by simpa using hprim_bound x⟩
  have hbv : ∀ u : ℝ → ℝ, IsC1Compact1D u →
      |∫ x : ℝ, u x * oscDensity x| ≤ 2 * ∫ x : ℝ, |deriv u x| := hpt.1.mpr hex_c
  have hinterv : ∀ a b : ℝ, a ≤ b → |∫ x in a..b, oscDensity x| ≤ 4 := by
    have := hpt.2.mp hex_c
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using this
  have hdiv_step : ∀ k : ℕ,
      (Real.pi / 48) * (1 / ((k : ℝ) + 1)) ≤
        ∫ t in (2 * (k : ℝ) * Real.pi)..(2 * ((k + 1 : ℕ) : ℝ) * Real.pi), |oscDensity t| := by
    intro k
    let a := 2 * (k : ℝ) * Real.pi
    let b := a + Real.pi / 3
    let c := 2 * ((k + 1 : ℕ) : ℝ) * Real.pi
    have hab : a ≤ b := by dsimp only [a, b]; linarith [Real.pi_pos]
    have hbc : b ≤ c := by dsimp only [a, b, c]; push_cast; linarith [Real.pi_pos]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.abs.intervalIntegrable (μ := volume) a b)
      (hcont.abs.intervalIntegrable (μ := volume) b c)
    have hbc_nonneg : 0 ≤ ∫ t in b..c, |oscDensity t| :=
      intervalIntegral.integral_nonneg hbc fun t _ => abs_nonneg _
    have hlower : (Real.pi / 48) * (1 / ((k : ℝ) + 1)) ≤ ∫ t in a..b, |oscDensity t| := by
      have hconst_le : ∫ t in a..b, (1 / (16 * ((k : ℝ) + 1))) ≤ ∫ t in a..b, |oscDensity t| := by
        refine intervalIntegral.integral_mono_on hab
          (continuous_const.intervalIntegrable a b)
          (hcont.abs.intervalIntegrable a b) fun t ht => ?_
        unfold oscDensity
        rw [abs_div, abs_of_pos (hsqrt_pos t)]
        have hcos : 1 / 2 ≤ Real.cos t := by
          have hshift : Real.cos t = Real.cos (t - a) := by
            conv_lhs => rw [show t = (t - a) + (k : ℕ) * (2 * Real.pi) by dsimp only [a]; ring]
            rw [Real.cos_add_nat_mul_two_pi]
          have hta_le : t - a ≤ Real.pi / 3 := by
            have := ht.2
            dsimp only [b] at this
            linarith
          rw [hshift, ← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [ht.1], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            hta_le
        have hcos_abs : 1 / 2 ≤ |Real.cos t| := le_trans hcos (le_abs_self _)
        have hden_le : Real.sqrt (1 + t ^ 2) ≤ 8 * ((k : ℝ) + 1) := by
          have ht0 : 0 ≤ t := by
            have ha0 : 0 ≤ a := by dsimp only [a]; positivity
            linarith [ht.1]
          have h1 : Real.sqrt (1 + t ^ 2) ≤ 1 + t := by
            rw [Real.sqrt_le_iff]
            exact ⟨by linarith, by nlinarith⟩
          have h2 : t ≤ 2 * ((k : ℝ) + 1) * Real.pi := by
            dsimp only [a, b] at ht
            linarith [ht.2, Real.pi_pos]
          have hpi : Real.pi < 3.5 := lt_trans Real.pi_lt_d2 (by norm_num)
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        calc 1 / (16 * ((k : ℝ) + 1))
            = (1 / 2) / (8 * ((k : ℝ) + 1)) := by rw [div_div]; congr 1; ring
          _ ≤ |Real.cos t| / Real.sqrt (1 + t ^ 2) :=
              div_le_div₀ (by positivity) hcos_abs (hsqrt_pos t) hden_le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_le
      have hba : b - a = Real.pi / 3 := by dsimp only [a, b]; ring
      rw [hba] at hconst_le
      calc (Real.pi / 48) * (1 / ((k : ℝ) + 1))
          = Real.pi / 3 * (1 / (16 * ((k : ℝ) + 1))) := by
              rw [div_mul_div_comm, div_mul_div_comm, mul_one]; congr 1; ring
        _ ≤ ∫ t in a..b, |oscDensity t| := hconst_le
    linarith
  have hdiv_sum : ∀ N : ℕ,
      (Real.pi / 48) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) ≤
        ∫ t in (0 : ℝ)..(2 * (N : ℝ) * Real.pi), |oscDensity t| := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.abs.intervalIntegrable (μ := volume) 0 (2 * (N : ℝ) * Real.pi))
        (hcont.abs.intervalIntegrable (μ := volume) (2 * (N : ℝ) * Real.pi)
          (2 * ((N + 1 : ℕ) : ℝ) * Real.pi))
      rw [← hsplit]
      exact add_le_add ih (hdiv_step N)
  have hdiv_B : ∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ B < ∫ x in (0 : ℝ)..R, |oscDensity x| := by
    intro B
    have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hEv := (tendsto_atTop.mp htend) ((max B 0 + 1) * (48 / Real.pi))
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨N0, hN0⟩ := hEv
    let N := max N0 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hNge : N0 ≤ N := le_max_left _ _
    refine ⟨2 * (N : ℝ) * Real.pi, by positivity, ?_⟩
    have hsum := hN0 N hNge
    have h1 := hdiv_sum N
    have hmul : max B 0 + 1 ≤ (Real.pi / 48) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
      have hpos : 0 < Real.pi / 48 := by positivity
      have := mul_le_mul_of_nonneg_left hsum hpos.le
      have hcancel : Real.pi / 48 * ((max B 0 + 1) * (48 / Real.pi)) = max B 0 + 1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
      linarith
    linarith [le_max_left B 0]
  have hnot_int : ¬ Integrable (fun x : ℝ => |oscDensity x|) := by
    intro hint
    obtain ⟨R, hRpos, hRgt⟩ := hdiv_B (∫ x : ℝ, |oscDensity x|)
    have hle : ∫ x in (0 : ℝ)..R, |oscDensity x| ≤ ∫ x : ℝ, |oscDensity x| := by
      rw [intervalIntegral.integral_of_le hRpos.le]
      exact setIntegral_le_integral hint (ae_of_all _ fun _ => abs_nonneg _)
    linarith
  exact ⟨hc1, hnot_int, hdiv_B, hprim_bound, hbv, hinterv⟩

/-! ### Section 2: Part 2 — General `d`-Dimensional Phuc–Torres Sufficiency & Box-Perimeter Bound -/

private lemma euclidNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

private lemma abs_le_euclidNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ euclidNorm v := by
  unfold euclidNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

private lemma abs_sum_mul_le_euclidNorm {d : ℕ} (u v : Fin d → ℝ) :
    |∑ i : Fin d, u i * v i| ≤ euclidNorm u * euclidNorm v := by
  unfold euclidNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (u i))]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

private lemma euclidNorm_le_sum_abs {d : ℕ} (v : Fin d → ℝ) :
    euclidNorm v ≤ ∑ i : Fin d, |v i| := by
  unfold euclidNorm
  rw [Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun i _ => abs_nonneg (v i), ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
    (abs_nonneg (v i))

private lemma hasDerivAt_update_of_contDiff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) (x : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (fderiv ℝ f x (Pi.single i 1)) (x i) := by
  have hupd : (fun t : ℝ => f (Function.update x i t)) =
      fun t : ℝ => f (x + (t - x i) • Pi.single i (1 : ℝ)) := by
    funext t
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  rw [hupd]
  have hline : HasDerivAt (fun t : ℝ => x + (t - x i) • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) (x i) := by
    have h1 : HasDerivAt (fun t : ℝ => t - x i) (1 : ℝ) (x i) :=
      (hasDerivAt_id (x i)).sub_const (x i)
    have h2 : HasDerivAt (fun t : ℝ => (t - x i) • Pi.single i (1 : ℝ))
        ((1 : ℝ) • Pi.single i (1 : ℝ)) (x i) := h1.smul_const _
    simpa using h2.const_add x
  have h0 : x + (x i - x i) • Pi.single i (1 : ℝ) = x := by simp
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (x i - x i) • Pi.single i (1 : ℝ)) := by
    rw [h0]
    exact (hf.differentiable (by simp) x).hasFDerivAt
  exact hfd.comp_hasDerivAt (x i) hline

private lemma partialDeriv_eq_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv f i x = fderiv ℝ f x (Pi.single i 1) :=
  (hasDerivAt_update_of_contDiff hf i x).deriv

private lemma continuous_partialDeriv {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (partialDeriv f i) := by
  have hEq : partialDeriv f i = fun x => fderiv ℝ f x (Pi.single i 1) :=
    funext fun x => partialDeriv_eq_fderiv hf i x
  rw [hEq]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma hasCompactSupport_partialDeriv {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : HasCompactSupport u) (i : Fin d) : HasCompactSupport (partialDeriv u i) := by
  refine HasCompactSupport.of_support_subset_isCompact hu fun x hx => ?_
  by_contra hnot
  apply hx
  have hev : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hupd_cont : ContinuousAt (fun t : ℝ => Function.update x i t) (x i) := by
    have hupd : (fun t : ℝ => Function.update x i t) =
        fun t : ℝ => x + (t - x i) • Pi.single i (1 : ℝ) := by
      funext t j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    rw [hupd]
    fun_prop
  have hupd_at : Function.update x i (x i) = x := Function.update_eq_self i x
  have hev1 : (fun t => u (Function.update x i t)) =ᶠ[𝓝 (x i)] fun _ => (0 : ℝ) := by
    have hcomp := hupd_cont.tendsto
    rw [hupd_at] at hcomp
    exact hcomp.eventually hev
  unfold partialDeriv
  simpa using hev1.deriv_eq

private lemma continuous_divergence {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : ContDiff ℝ 1 F) : Continuous (divergence F) := by
  unfold divergence
  refine continuous_finsetSum _ fun i _ => ?_
  have hFi : ContDiff ℝ 1 (fun y => F y i) := (contDiff_apply ℝ ℝ i).comp hF
  exact continuous_partialDeriv hFi i

private lemma continuous_euclidNorm_grad {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (fun x => euclidNorm (grad u x)) := by
  unfold euclidNorm grad
  exact (continuous_finsetSum _ fun i _ => (continuous_partialDeriv hu i).pow 2).sqrt

private lemma hasCompactSupport_euclidNorm_grad {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (fun x => euclidNorm (grad u x)) := by
  refine HasCompactSupport.of_support_subset_isCompact hu fun x hx => ?_
  by_contra hnot
  apply hx
  unfold euclidNorm grad
  have hzero : ∀ i : Fin d, partialDeriv u i x = 0 := fun i => by
    by_contra hne
    have hmem : x ∈ tsupport (partialDeriv u i) := subset_tsupport _ hne
    have hsub : tsupport (partialDeriv u i) ⊆ tsupport u := by
      refine closure_minimal (fun y hy => ?_) (isClosed_tsupport u)
      by_contra hy_not
      apply hy
      have hev : u =ᶠ[𝓝 y] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hy_not
      have hupd : (fun t : ℝ => Function.update y i t) =
          fun t : ℝ => y + (t - y i) • Pi.single i (1 : ℝ) := by
        funext t j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
      have hupd_cont : ContinuousAt (fun t : ℝ => Function.update y i t) (y i) := by
        rw [hupd]; fun_prop
      have hcomp := hupd_cont.tendsto
      rw [Function.update_eq_self] at hcomp
      have hev1 : (fun t => u (Function.update y i t)) =ᶠ[𝓝 (y i)] fun _ => (0 : ℝ) :=
        hcomp.eventually hev
      unfold partialDeriv
      simpa using hev1.deriv_eq
    exact hnot (hsub hmem)
  simp [hzero]

private def ins {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i t y

private lemma insertNth_update_eq {m : ℕ} (i : Fin (m + 1)) (t s : ℝ) (y : Fin m → ℝ) :
    Function.update (ins i t y) i s = ins i s y := by
  funext j
  refine i.succAboveCases ?_ ?_ j
  · simp [ins]
  · intro k
    unfold ins
    rw [Function.update_of_ne (Fin.succAbove_ne i k), Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]

private lemma contDiff_insertNth {m : ℕ} (i : Fin (m + 1)) (y : Fin m → ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => ins i t y) := by
  rw [contDiff_pi]
  intro j
  refine i.succAboveCases ?_ ?_ j
  · simp only [ins, Fin.insertNth_apply_same]
    exact contDiff_id
  · intro k
    simp only [ins, Fin.insertNth_apply_succAbove]
    exact contDiff_const

private lemma ibp_coord {m : ℕ} (i : Fin (m + 1))
    {F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)} (hF : ContDiff ℝ 1 F)
    {u : (Fin (m + 1) → ℝ) → ℝ} (hu : IsC1Compact (m + 1) u) :
    ∫ x : Fin (m + 1) → ℝ, u x * partialDeriv (fun z => F z i) i x =
      -∫ x : Fin (m + 1) → ℝ, partialDeriv u i x * F x i := by
  have hFi : ContDiff ℝ 1 (fun z => F z i) := (contDiff_apply ℝ ℝ i).comp hF
  have hint1 : Integrable (fun x : Fin (m + 1) → ℝ => u x * partialDeriv (fun z => F z i) i x) :=
    (hu.1.continuous.mul (continuous_partialDeriv hFi i)).integrable_of_hasCompactSupport
      (hu.2.mul_right)
  have hint2 : Integrable (fun x : Fin (m + 1) → ℝ => partialDeriv u i x * F x i) :=
    ((continuous_partialDeriv hu.1 i).mul hFi.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_partialDeriv hu.2 i).mul_right)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm e
  have hcomp1 : ∫ x : Fin (m + 1) → ℝ, u x * partialDeriv (fun z => F z i) i x =
      ∫ p : ℝ × (Fin m → ℝ), u (ins i p.1 p.2) *
        partialDeriv (fun z => F z i) i (ins i p.1 p.2) ∂(volume.prod volume) := by
    rw [← hmp_symm.integral_comp']
    rfl
  have hcomp2 : ∫ x : Fin (m + 1) → ℝ, partialDeriv u i x * F x i =
      ∫ p : ℝ × (Fin m → ℝ), partialDeriv u i (ins i p.1 p.2) *
        F (ins i p.1 p.2) i ∂(volume.prod volume) := by
    rw [← hmp_symm.integral_comp']
    rfl
  have hint1_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      u (ins i p.1 p.2) * partialDeriv (fun z => F z i) i (ins i p.1 p.2))
      (volume.prod volume) := hmp_symm.integrable_comp_of_integrable hint1
  have hint2_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      partialDeriv u i (ins i p.1 p.2) * F (ins i p.1 p.2) i)
      (volume.prod volume) := hmp_symm.integrable_comp_of_integrable hint2
  rw [hcomp1, hcomp2, integral_prod_symm _ hint1_p, integral_prod_symm _ hint2_p, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hu_y : IsC1Compact1D (fun t => u (ins i t y)) := by
    refine ⟨hu.1.comp (contDiff_insertNth i y), ?_⟩
    obtain ⟨C, hC⟩ := hu.2.isBounded.subset_closedBall (0 : Fin (m + 1) → ℝ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -C) (b := C))
      fun t ht => ?_
    have hmem : ins i t y ∈ tsupport u := subset_tsupport u ht
    have hb := hC hmem
    simp only [Metric.mem_closedBall, dist_zero_right] at hb
    have hti : |t| ≤ C := by
      have h1 := norm_le_pi_norm (ins i t y) i
      simpa [ins, Real.norm_eq_abs] using le_trans h1 hb
    exact abs_le.mp hti
  have hG_y : ContDiff ℝ 1 (fun t => F (ins i t y) i) :=
    hFi.comp (contDiff_insertNth i y)
  have h1 : ∀ t, partialDeriv (fun z => F z i) i (ins i t y) =
      deriv (fun s => F (ins i s y) i) t := fun t => by
    unfold partialDeriv
    simp only [ins, Fin.insertNth_apply_same]
    exact congrArg (fun f => deriv f t) (funext fun s => congrArg (fun z => F z i)
      (insertNth_update_eq i t s y))
  have h2 : ∀ t, partialDeriv u i (ins i t y) =
      deriv (fun s => u (ins i s y)) t := fun t => by
    unfold partialDeriv
    simp only [ins, Fin.insertNth_apply_same]
    exact congrArg (fun f => deriv f t) (funext fun s => congrArg u
      (insertNth_update_eq i t s y))
  simp only [h1, h2]
  exact ibp_1d hu_y hG_y

private lemma part2_phuc_torres_hd (d : ℕ) (F : (Fin d → ℝ) → (Fin d → ℝ)) (M : ℝ)
    (hF : ContDiff ℝ 1 F) (_hM : 0 ≤ M) (hFM : ∀ x, euclidNorm (F x) ≤ M) :
    (∀ u : (Fin d → ℝ) → ℝ, IsC1Compact d u →
      |∫ x : Fin d → ℝ, u x * divergence F x| ≤
        M * ∫ x : Fin d → ℝ, euclidNorm (grad u x)) ∧
    (∀ a b : Fin d → ℝ, (∀ i, a i ≤ b i) →
      |∫ x in axisBox a b, divergence F x| ≤ M * boxPerimeter a b) := by
  cases d with
  | zero =>
    constructor
    · intro u _
      have hdiv : ∀ x : Fin 0 → ℝ, divergence F x = 0 := fun x => by simp [divergence]
      have hgr : ∀ x : Fin 0 → ℝ, euclidNorm (grad u x) = 0 := fun x => by simp [euclidNorm]
      simp [hdiv, hgr]
    · intro a b _
      have hdiv : ∀ x : Fin 0 → ℝ, divergence F x = 0 := fun x => by simp [divergence]
      simp [hdiv, boxPerimeter]
  | succ m =>
    constructor
    · intro u hu
      have hFi : ∀ i : Fin (m + 1), ContDiff ℝ 1 (fun z => F z i) := fun i =>
        (contDiff_apply ℝ ℝ i).comp hF
      have hint_term : ∀ i : Fin (m + 1),
          Integrable (fun x : Fin (m + 1) → ℝ => u x * partialDeriv (fun z => F z i) i x) :=
        fun i => (hu.1.continuous.mul (continuous_partialDeriv (hFi i) i)).integrable_of_hasCompactSupport
          hu.2.mul_right
      have hint_ibp : ∀ i : Fin (m + 1),
          Integrable (fun x : Fin (m + 1) → ℝ => partialDeriv u i x * F x i) :=
        fun i => ((continuous_partialDeriv hu.1 i).mul (hFi i).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_partialDeriv hu.2 i).mul_right)
      have hdiv_ibp : ∫ x : Fin (m + 1) → ℝ, u x * divergence F x =
          -∫ x : Fin (m + 1) → ℝ, ∑ i : Fin (m + 1), partialDeriv u i x * F x i := by
        have hsum_eq : (fun x => u x * divergence F x) =
            fun x => ∑ i : Fin (m + 1), u x * partialDeriv (fun z => F z i) i x := by
          funext x; simp [divergence, Finset.mul_sum]
        rw [hsum_eq, integral_finsetSum _ fun i _ => hint_term i]
        have hcongr : ∑ i : Fin (m + 1), ∫ x : Fin (m + 1) → ℝ,
              u x * partialDeriv (fun z => F z i) i x =
            ∑ i : Fin (m + 1), -∫ x : Fin (m + 1) → ℝ, partialDeriv u i x * F x i :=
          Finset.sum_congr rfl fun i _ => ibp_coord i hF hu
        rw [hcongr, Finset.sum_neg_distrib, integral_finsetSum _ fun i _ => hint_ibp i]
      rw [hdiv_ibp, abs_neg]
      have hint_inner : Integrable (fun x : Fin (m + 1) → ℝ =>
          ∑ i : Fin (m + 1), partialDeriv u i x * F x i) :=
        integrable_finsetSum _ fun i _ => hint_ibp i
      have hint_grad : Integrable (fun x : Fin (m + 1) → ℝ => euclidNorm (grad u x)) :=
        (continuous_euclidNorm_grad hu.1).integrable_of_hasCompactSupport
          (hasCompactSupport_euclidNorm_grad hu.2)
      calc |∫ x, ∑ i : Fin (m + 1), partialDeriv u i x * F x i|
          ≤ ∫ x, |∑ i : Fin (m + 1), partialDeriv u i x * F x i| := abs_integral_le_integral_abs
        _ ≤ ∫ x, M * euclidNorm (grad u x) := by
            refine integral_mono hint_inner.abs (hint_grad.const_mul M) fun x => ?_
            calc |∑ i : Fin (m + 1), partialDeriv u i x * F x i|
                ≤ euclidNorm (grad u x) * euclidNorm (F x) :=
                  abs_sum_mul_le_euclidNorm (grad u x) (F x)
              _ ≤ euclidNorm (grad u x) * M :=
                  mul_le_mul_of_nonneg_left (hFM x) (euclidNorm_nonneg _)
              _ = M * euclidNorm (grad u x) := mul_comm _ _
        _ = M * ∫ x, euclidNorm (grad u x) := integral_const_mul M _
    · intro a b hab
      have hbox_compact : IsCompact (axisBox a b) :=
        isCompact_univ_pi fun i => isCompact_Icc
      have hbox_meas : MeasurableSet (axisBox a b) := hbox_compact.measurableSet
      have hFi : ∀ i : Fin (m + 1), ContDiff ℝ 1 (fun z => F z i) := fun i =>
        (contDiff_apply ℝ ℝ i).comp hF
      have hint_on : ∀ i : Fin (m + 1),
          IntegrableOn (fun x => partialDeriv (fun z => F z i) i x) (axisBox a b) volume :=
        fun i => (continuous_partialDeriv (hFi i) i).continuousOn.integrableOn_compact hbox_compact
      have hsum_box : ∫ x in axisBox a b, divergence F x =
          ∑ i : Fin (m + 1), ∫ x in axisBox a b, partialDeriv (fun z => F z i) i x := by
        unfold divergence
        exact integral_finsetSum _ fun i _ => hint_on i
      rw [hsum_box]
      have hcoord_bound : ∀ i : Fin (m + 1),
          |∫ x in axisBox a b, partialDeriv (fun z => F z i) i x| ≤
            2 * M * ∏ j ∈ Finset.univ.erase i, (b j - a j) := by
        intro i
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
        have hmp_symm : MeasurePreserving e.symm volume volume :=
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm e
        let box_i : Set (Fin m → ℝ) := axisBox (a ∘ i.succAbove) (b ∘ i.succAbove)
        have hbox_i_compact : IsCompact box_i := isCompact_univ_pi fun j => isCompact_Icc
        have hbox_i_meas : MeasurableSet box_i := hbox_i_compact.measurableSet
        have hmem_equiv : ∀ (t : ℝ) (y : Fin m → ℝ),
            ins i t y ∈ axisBox a b ↔ t ∈ Set.Icc (a i) (b i) ∧ y ∈ box_i := by
          intro t y
          constructor
          · intro h
            refine ⟨?_, fun j _ => ?_⟩
            · simpa [ins] using h i (Set.mem_univ i)
            · simpa [ins, box_i, Function.comp] using h (i.succAbove j) (Set.mem_univ _)
          · rintro ⟨ht, hy⟩ k _
            refine i.succAboveCases ?_ ?_ k
            · simpa [ins] using ht
            · intro j
              simpa [ins, box_i, Function.comp] using hy j (Set.mem_univ j)
        have hind_int : Integrable ((axisBox a b).indicator
            (fun x => partialDeriv (fun z => F z i) i x)) volume :=
          (integrable_indicator_iff hbox_meas).mpr (hint_on i)
        have hcomp : ∫ x in axisBox a b, partialDeriv (fun z => F z i) i x =
            ∫ y in box_i, (F (ins i (b i) y) i - F (ins i (a i) y) i) := by
          rw [← integral_indicator hbox_meas]
          have hpull : ∫ x : Fin (m + 1) → ℝ,
                (axisBox a b).indicator (fun x => partialDeriv (fun z => F z i) i x) x =
              ∫ p : ℝ × (Fin m → ℝ),
                (axisBox a b).indicator (fun x => partialDeriv (fun z => F z i) i x)
                  (ins i p.1 p.2) ∂(volume.prod volume) := by
            rw [← hmp_symm.integral_comp']
            rfl
          have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
              (axisBox a b).indicator (fun x => partialDeriv (fun z => F z i) i x)
                (ins i p.1 p.2)) (volume.prod volume) :=
            hmp_symm.integrable_comp_of_integrable hind_int
          rw [hpull, integral_prod_symm _ hint_p, ← integral_indicator hbox_i_meas]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          by_cases hy : y ∈ box_i
          · rw [Set.indicator_of_mem hy]
            have hEq_t : (fun t : ℝ => (axisBox a b).indicator
                (fun x => partialDeriv (fun z => F z i) i x) (ins i t y)) =
                (Set.Icc (a i) (b i)).indicator
                  (fun t => deriv (fun s => F (ins i s y) i) t) := by
              funext t
              by_cases ht : t ∈ Set.Icc (a i) (b i)
              · rw [Set.indicator_of_mem ((hmem_equiv t y).mpr ⟨ht, hy⟩), Set.indicator_of_mem ht]
                unfold partialDeriv
                simp only [ins, Fin.insertNth_apply_same]
                exact congrArg (fun f => deriv f t) (funext fun s => congrArg (fun z => F z i)
                  (insertNth_update_eq i t s y))
              · rw [Set.indicator_of_notMem (fun h => ht ((hmem_equiv t y).mp h).1),
                  Set.indicator_of_notMem ht]
            dsimp only
            rw [hEq_t, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (hab i)]
            have hG_y : ContDiff ℝ 1 (fun s => F (ins i s y) i) :=
              (hFi i).comp (contDiff_insertNth i y)
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s _ => (hG_y.differentiable (by simp) s).hasDerivAt)
              ((hG_y.continuous_deriv le_rfl).intervalIntegrable (a i) (b i))
          · rw [Set.indicator_of_notMem hy]
            have hzero : ∀ t : ℝ, (axisBox a b).indicator
                (fun x => partialDeriv (fun z => F z i) i x) (ins i t y) = 0 := fun t =>
              Set.indicator_of_notMem (fun h => hy ((hmem_equiv t y).mp h).2) _
            simp [hzero]
        rw [hcomp]
        have hcont_diff : Continuous (fun y : Fin m → ℝ =>
            F (ins i (b i) y) i - F (ins i (a i) y) i) := by
          have h1 : Continuous (fun y : Fin m → ℝ => ins i (b i) y) := by
            rw [continuous_pi_iff]
            intro k
            refine i.succAboveCases ?_ ?_ k
            · simpa [ins] using continuous_const
            · intro j; simpa [ins] using continuous_apply j
          have h2 : Continuous (fun y : Fin m → ℝ => ins i (a i) y) := by
            rw [continuous_pi_iff]
            intro k
            refine i.succAboveCases ?_ ?_ k
            · simpa [ins] using continuous_const
            · intro j; simpa [ins] using continuous_apply j
          exact ((hFi i).continuous.comp h1).sub ((hFi i).continuous.comp h2)
        have hvol_i : (volume box_i).toReal = ∏ j ∈ Finset.univ.erase i, (b j - a j) := by
          have hpi : volume box_i = ∏ j : Fin m, ENNReal.ofReal (b (i.succAbove j) - a (i.succAbove j)) := by
            change Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
              (Set.univ.pi fun j => Set.Icc (a (i.succAbove j)) (b (i.succAbove j))) = _
            rw [Measure.pi_pi]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp [Real.volume_Icc]
          rw [hpi, ENNReal.toReal_prod]
          have htoReal : ∏ j : Fin m, (ENNReal.ofReal (b (i.succAbove j) - a (i.succAbove j))).toReal =
              ∏ j : Fin m, (b (i.succAbove j) - a (i.succAbove j)) :=
            Finset.prod_congr rfl fun j _ =>
              ENNReal.toReal_ofReal (sub_nonneg.mpr (hab (i.succAbove j)))
          rw [htoReal]
          refine Finset.prod_nbij (fun j : Fin m => i.succAbove j) ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩
          · intro j₁ _ j₂ _ h
            exact Fin.succAbove_right_injective h
          · intro k hk
            rcases Finset.mem_erase.mp hk with ⟨hne, _⟩
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨j, Finset.mem_univ j, rfl⟩
          · intro j _; rfl
        calc |∫ y in box_i, (F (ins i (b i) y) i - F (ins i (a i) y) i)|
            ≤ ∫ y in box_i, |F (ins i (b i) y) i - F (ins i (a i) y) i| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in box_i, (2 * M) := by
              refine setIntegral_mono_on
                (hcont_diff.abs.continuousOn.integrableOn_compact hbox_i_compact)
                (continuous_const.continuousOn.integrableOn_compact hbox_i_compact) hbox_i_meas fun y _ => ?_
              calc |F (ins i (b i) y) i - F (ins i (a i) y) i|
                  ≤ |F (ins i (b i) y) i| + |F (ins i (a i) y) i| := abs_sub _ _
                _ ≤ M + M := add_le_add
                    (le_trans (abs_le_euclidNorm _ i) (hFM _))
                    (le_trans (abs_le_euclidNorm _ i) (hFM _))
                _ = 2 * M := by ring
          _ = (volume box_i).toReal * (2 * M) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
          _ = 2 * M * ∏ j ∈ Finset.univ.erase i, (b j - a j) := by
              rw [hvol_i, mul_comm]
      calc |∑ i : Fin (m + 1), ∫ x in axisBox a b, partialDeriv (fun z => F z i) i x|
          ≤ ∑ i : Fin (m + 1), |∫ x in axisBox a b, partialDeriv (fun z => F z i) i x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 1), (2 * M * ∏ j ∈ Finset.univ.erase i, (b j - a j)) :=
            Finset.sum_le_sum fun i _ => hcoord_bound i
        _ = M * boxPerimeter a b := by
            unfold boxPerimeter
            rw [← Finset.mul_sum]
            ring

/-! ### Section 3: Part 3 — General `d`-Dimensional Williams–Ziemer Necessity & Product Cutoffs -/

private noncomputable def bump1D (t : ℝ) : ℝ :=
  plateau1D (-1) 1 1 t

private lemma isC1Compact1D_bump1D : IsC1Compact1D bump1D :=
  isC1Compact1D_plateau1D (by norm_num) zero_lt_one

private lemma bump1D_bounds (t : ℝ) : 0 ≤ bump1D t ∧ bump1D t ≤ 1 :=
  plateau1D_bounds (by norm_num) zero_lt_one t

private lemma bump1D_eq_one {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : bump1D t = 1 :=
  plateau1D_eq_one zero_lt_one ht

private lemma bump1D_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : bump1D t = 0 := by
  unfold bump1D
  rcases le_or_gt t (-2) with hle | hgt
  · unfold plateau1D
    rw [hermiteRamp_zero_of_le (by linarith), hermiteRamp_zero_of_le (by linarith), sub_self]
  · have hge : 2 ≤ t := by
      rcases le_total 0 t with ht0 | ht0
      · rwa [abs_of_nonneg ht0] at ht
      · rw [abs_of_nonpos ht0] at ht; linarith
    unfold plateau1D
    rw [hermiteRamp_one_of_ge (by linarith), hermiteRamp_one_of_ge (by linarith), sub_self]

private lemma integral_abs_deriv_bump1D : ∫ t : ℝ, |deriv bump1D t| = 2 :=
  integral_abs_deriv_plateau1D (by norm_num) zero_lt_one

private lemma integral_abs_bump1D_le : ∫ t : ℝ, |bump1D t| ≤ 4 := by
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (-2 : ℝ) 2 → |bump1D t| = 0 := fun t ht => by
    have h2 : 2 ≤ |t| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [bump1D_eq_zero h2, abs_zero]
  rw [(integral_compact_eq_interval (by norm_num) isC1Compact1D_bump1D.1.continuous.abs hsupp).2]
  calc ∫ t in (-2 : ℝ)..2, |bump1D t|
      ≤ ∫ _ in (-2 : ℝ)..2, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (isC1Compact1D_bump1D.1.continuous.abs.intervalIntegrable (-2) 2)
          (continuous_const.intervalIntegrable (-2) 2) fun t _ => ?_
        rw [abs_of_nonneg (bump1D_bounds t).1]
        exact (bump1D_bounds t).2
    _ = 4 := by norm_num

private noncomputable def prodCutoff {d : ℕ} (x : Fin d → ℝ) (r : ℝ) (y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, bump1D ((y i - x i) / r)

private lemma part3_williams_ziemer (d : ℕ) (_hd : 1 ≤ d) :
    (∀ (x : Fin d → ℝ) (r : ℝ), 0 < r →
      ∃ φ : (Fin d → ℝ) → ℝ,
        IsC1Compact d φ ∧
        (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
        (∀ y ∈ axisBox (fun i => x i - r) (fun i => x i + r), φ y = 1) ∧
        (∀ y, (∃ i, 2 * r ≤ |y i - x i|) → φ y = 0) ∧
        ∫ y : Fin d → ℝ, euclidNorm (grad φ y) ≤
          2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * r ^ (d - 1)) ∧
    (∀ (μ : Measure (Fin d → ℝ)) (K : ℝ), 0 ≤ K →
      (∀ φ : (Fin d → ℝ) → ℝ, IsC1Compact d φ → (∀ y, 0 ≤ φ y) →
        ∫⁻ y, ENNReal.ofReal (φ y) ∂μ ≤
          ENNReal.ofReal (K * ∫ y : Fin d → ℝ, euclidNorm (grad φ y))) →
      ∀ (x : Fin d → ℝ) (r : ℝ), 0 < r →
        μ {y | euclidNorm (y - x) ≤ r} ≤
          μ (axisBox (fun i => x i - r) (fun i => x i + r)) ∧
        μ (axisBox (fun i => x i - r) (fun i => x i + r)) ≤
          ENNReal.ofReal (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * K * r ^ (d - 1))) := by
  have hcutoff : ∀ (x : Fin d → ℝ) (r : ℝ), 0 < r →
      IsC1Compact d (prodCutoff x r) ∧
      (∀ y, 0 ≤ prodCutoff x r y ∧ prodCutoff x r y ≤ 1) ∧
      (∀ y ∈ axisBox (fun i => x i - r) (fun i => x i + r), prodCutoff x r y = 1) ∧
      (∀ y, (∃ i, 2 * r ≤ |y i - x i|) → prodCutoff x r y = 0) ∧
      ∫ y : Fin d → ℝ, euclidNorm (grad (prodCutoff x r) y) ≤
        2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * r ^ (d - 1) := by
    intro x r hr
    let φ := prodCutoff x r
    have hφ_c1 : ContDiff ℝ 1 φ := by
      unfold φ prodCutoff
      suffices ∀ s : Finset (Fin d), ContDiff ℝ 1 (fun y : Fin d → ℝ => ∏ i ∈ s, bump1D ((y i - x i) / r)) from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Fin d → ℝ => (1 : ℝ)))
      | @insert a s ha ih =>
        have hEq : (fun y : Fin d → ℝ => ∏ i ∈ insert a s, bump1D ((y i - x i) / r)) =
            fun y => bump1D ((y a - x a) / r) * ∏ i ∈ s, bump1D ((y i - x i) / r) := by
          funext y; exact Finset.prod_insert ha
        rw [hEq]
        have haff : ContDiff ℝ 1 (fun y : Fin d → ℝ => (y a - x a) / r) :=
          ((contDiff_apply ℝ ℝ a).sub contDiff_const).div_const r
        exact (isC1Compact1D_bump1D.1.comp haff).mul ih
    have hφ_zero : ∀ y, (∃ i, 2 * r ≤ |y i - x i|) → φ y = 0 := by
      rintro y ⟨i, hi⟩
      unfold φ prodCutoff
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      apply bump1D_eq_zero
      rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
      exact hi
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi (s := fun i => Set.Icc (x i - 2 * r) (x i + 2 * r))
          fun _ => isCompact_Icc)
        fun y hy => ?_
      by_contra hnot
      apply hy
      apply hφ_zero
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall,
        not_and_or, not_le] at hnot
      obtain ⟨i, hi | hi⟩ := hnot
      · exact ⟨i, by rw [abs_of_nonpos (by linarith)]; linarith⟩
      · exact ⟨i, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    have hφ_bounds : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y =>
      ⟨Finset.prod_nonneg fun i _ => (bump1D_bounds _).1,
       Finset.prod_le_one (fun i _ => (bump1D_bounds _).1) (fun i _ => (bump1D_bounds _).2)⟩
    have hφ_one : ∀ y ∈ axisBox (fun i => x i - r) (fun i => x i + r), φ y = 1 := by
      intro y hy
      unfold φ prodCutoff
      refine Finset.prod_eq_one fun i _ => bump1D_eq_one ?_
      have hi := hy i (Set.mem_univ i)
      simp only [Set.mem_Icc] at hi ⊢
      exact ⟨(le_div_iff₀ hr).mpr (by linarith [hi.1]), (div_le_iff₀ hr).mpr (by linarith [hi.2])⟩
    have hpd : ∀ i y, partialDeriv φ i y =
        (r⁻¹ * deriv bump1D ((y i - x i) / r)) *
          ∏ j ∈ Finset.univ.erase i, bump1D ((y j - x j) / r) := by
      intro i y
      have hupd : (fun t : ℝ => φ (Function.update y i t)) =
          fun t : ℝ => bump1D ((t - x i) / r) *
            ∏ j ∈ Finset.univ.erase i, bump1D ((y j - x j) / r) := by
        funext t
        unfold φ prodCutoff
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      unfold partialDeriv
      rw [hupd]
      have hd1 : HasDerivAt (fun t : ℝ => bump1D ((t - x i) / r))
          (deriv bump1D ((y i - x i) / r) * (1 / r)) (y i) :=
        ((isC1Compact1D_bump1D.1.differentiable (by simp) _).hasDerivAt).comp (y i)
          (((hasDerivAt_id (y i)).sub_const (x i)).div_const r)
      have hd2 := hd1.mul_const (∏ j ∈ Finset.univ.erase i, bump1D ((y j - x j) / r))
      rw [hd2.deriv]
      ring
    have hgrad_int : ∫ y : Fin d → ℝ, euclidNorm (grad φ y) ≤
        2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * r ^ (d - 1) := by
      have hint_norm : Integrable (fun y : Fin d → ℝ => euclidNorm (grad φ y)) :=
        (continuous_euclidNorm_grad hφ_c1).integrable_of_hasCompactSupport
          (hasCompactSupport_euclidNorm_grad hφ_supp)
      have hint_pd : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ => |partialDeriv φ i y|) :=
        fun i => (continuous_partialDeriv hφ_c1 i).abs.integrable_of_hasCompactSupport
          (hasCompactSupport_partialDeriv hφ_supp i).abs
      have hterm : ∀ i : Fin d, ∫ y : Fin d → ℝ, |partialDeriv φ i y| ≤
          2 * (4 * r) ^ (d - 1) := by
        intro i
        let g : Fin d → ℝ → ℝ := fun j t =>
          if j = i then r⁻¹ * |deriv bump1D ((t - x i) / r)| else |bump1D ((t - x j) / r)|
        have hEq : (fun y : Fin d → ℝ => |partialDeriv φ i y|) =
            fun y => ∏ j : Fin d, g j (y j) := by
          funext y
          rw [hpd i y, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr), Finset.abs_prod,
            ← Finset.mul_prod_erase Finset.univ (fun j => g j (y j)) (Finset.mem_univ i)]
          dsimp only [g]
          rw [if_pos rfl]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [if_neg (Finset.mem_erase.mp hj).1]
        rw [hEq]
        have hprod_int : ∫ y : Fin d → ℝ, ∏ j : Fin d, g j (y j) = ∏ j : Fin d, ∫ t : ℝ, g j t :=
          MeasureTheory.integral_fintype_prod_eq_prod g
        rw [hprod_int]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hgi : ∫ t : ℝ, g i t = 2 := by
          dsimp only [g]
          simp only [↓reduceIte]
          rw [integral_const_mul,
            MeasureTheory.integral_sub_right_eq_self (fun t => |deriv bump1D (t / r)|) (x i),
            Measure.integral_comp_div (fun s => |deriv bump1D s|) r,
            abs_of_pos hr, smul_eq_mul, integral_abs_deriv_bump1D]
          field_simp
        have hgj : ∀ j ∈ Finset.univ.erase i, ∫ t : ℝ, g j t ≤ 4 * r := by
          intro j hj
          dsimp only [g]
          simp only [if_neg (Finset.mem_erase.mp hj).1]
          rw [MeasureTheory.integral_sub_right_eq_self (fun t => |bump1D (t / r)|) (x j),
            Measure.integral_comp_div (fun s => |bump1D s|) r,
            abs_of_pos hr, smul_eq_mul]
          linarith [mul_le_mul_of_nonneg_left integral_abs_bump1D_le hr.le]
        have hgj_nonneg : ∀ j ∈ Finset.univ.erase i, 0 ≤ ∫ t : ℝ, g j t := by
          intro j hj
          dsimp only [g]
          simp only [if_neg (Finset.mem_erase.mp hj).1]
          exact integral_nonneg fun _ => abs_nonneg _
        rw [hgi]
        have hprod_le : ∏ j ∈ Finset.univ.erase i, ∫ t : ℝ, g j t ≤
            ∏ _j ∈ Finset.univ.erase i, (4 * r) :=
          Finset.prod_le_prod hgj_nonneg hgj
        have hcard : (Finset.univ.erase i : Finset (Fin d)).card = d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_const, hcard] at hprod_le
        linarith
      calc ∫ y : Fin d → ℝ, euclidNorm (grad φ y)
          ≤ ∫ y : Fin d → ℝ, ∑ i : Fin d, |partialDeriv φ i y| :=
            integral_mono hint_norm (integrable_finsetSum _ fun i _ => hint_pd i)
              fun y => euclidNorm_le_sum_abs (grad φ y)
        _ = ∑ i : Fin d, ∫ y : Fin d → ℝ, |partialDeriv φ i y| :=
            integral_finsetSum _ fun i _ => hint_pd i
        _ ≤ ∑ _i : Fin d, (2 * (4 * r) ^ (d - 1)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * r ^ (d - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
            ring
    exact ⟨⟨hφ_c1, hφ_supp⟩, hφ_bounds, hφ_one, hφ_zero, hgrad_int⟩
  refine ⟨fun x r hr => ⟨prodCutoff x r, hcutoff x r hr⟩, ?_⟩
  intro μ K hK hμ x r hr
  let Q := axisBox (fun i => x i - r) (fun i => x i + r)
  have hsub : {y : Fin d → ℝ | euclidNorm (y - x) ≤ r} ⊆ Q := by
    intro y hy i _
    have hi : |y i - x i| ≤ r := le_trans (abs_le_euclidNorm (y - x) i) hy
    exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
  refine ⟨measure_mono hsub, ?_⟩
  obtain ⟨hφ_c1c, hφ_b, hφ_one, _, hφ_grad⟩ := hcutoff x r hr
  let φ := prodCutoff x r
  have hQ_meas : MeasurableSet Q := (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  have hQ_eq : μ Q = ∫⁻ y in Q, ENNReal.ofReal (φ y) ∂μ := by
    have hEq : Set.EqOn (fun y => ENNReal.ofReal (φ y)) (fun _ => (1 : ℝ≥0∞)) Q :=
      fun y hy => by
        dsimp only [φ]
        rw [hφ_one y hy, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun hQ_meas hEq, setLIntegral_one]
  calc μ Q
      = ∫⁻ y in Q, ENNReal.ofReal (φ y) ∂μ := hQ_eq
    _ ≤ ∫⁻ y, ENNReal.ofReal (φ y) ∂μ := setLIntegral_le_lintegral Q _
    _ ≤ ENNReal.ofReal (K * ∫ y : Fin d → ℝ, euclidNorm (grad φ y)) :=
        hμ φ hφ_c1c (fun y => (hφ_b y).1)
    _ ≤ ENNReal.ofReal (2 * (d : ℝ) * (4 : ℝ) ^ (d - 1) * K * r ^ (d - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have := mul_le_mul_of_nonneg_left hφ_grad hK
        linarith

/-! ### Section 4: Part 4 — Exact Discrete Coarea Formula & Three-Way Discrete Phuc–Torres Equivalence -/

private lemma graphPerim_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    graphPerim G X = ∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ X ∧ y ∉ X then (1 : ℝ) else 0 := by
  unfold graphPerim
  rw [← Fintype.sum_prod_type', Finset.sum_boole]

private lemma graphTV_eq_sum_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    graphTV G u = ∑ x : V, ∑ y : V, if G.Adj x y then max (u x - u y) 0 else 0 := by
  unfold graphTV
  have habs : ∀ a b : ℝ, |a - b| = max (a - b) 0 + max (b - a) 0 := fun a b => by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]
      ring
  have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then |u x - u y| else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then max (u x - u y) 0 else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then max (u y - u x) 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [habs]
  have hswap : (∑ x : V, ∑ y : V, if G.Adj x y then max (u y - u x) 0 else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then max (u x - u y) 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos ((G.adj_comm x y).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((G.adj_comm y x).mp h'))]
  rw [hsplit, hswap]
  ring

private lemma sorted_vals_strict {V : Type*} [Fintype V] [DecidableEq V] (u : V → ℝ) :
    let vals := (Finset.univ.image u).sort (· ≤ ·)
    (∀ i j (hi : i < vals.length) (hj : j < vals.length), i < j → vals[i] < vals[j]) ∧
    (∀ x : V, ∃ i, ∃ hi : i < vals.length, vals[i] = u x) := by
  intro vals
  have hpair : List.Pairwise (· ≤ ·) vals := Finset.pairwise_sort _ _
  have hnodup : vals.Nodup := Finset.sort_nodup _ _
  constructor
  · intro i j hi hj hij
    have hle : vals[i] ≤ vals[j] := List.pairwise_iff_getElem.mp hpair i j hi hj hij
    have hne : vals[i] ≠ vals[j] := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    exact lt_of_le_of_ne hle hne
  · intro x
    have hmem : u x ∈ vals := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ x))
    exact List.mem_iff_getElem.mp hmem

private lemma sum_Ico_getD_sub (l : List ℝ) {j i : ℕ} (hji : j ≤ i) :
    ∑ m ∈ Finset.Ico j i, (l.getD (m + 1) 0 - l.getD m 0) = l.getD i 0 - l.getD j 0 := by
  induction i with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hji
    subst hj; simp
  | succ i ih =>
    rcases eq_or_lt_of_le hji with rfl | hlt
    · simp
    · have hjle : j ≤ i := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hjle, ih hjle]
      ring

private lemma part4_discrete_coarea {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    let vals := (Finset.univ.image u).sort (· ≤ ·)
    graphTV G u =
      ∑ m ∈ Finset.range (vals.length - 1),
        (vals.getD (m + 1) 0 - vals.getD m 0) *
          graphPerim G (Finset.univ.filter (fun v => vals.getD m 0 < u v)) := by
  intro vals
  obtain ⟨hstrict, hex⟩ := sorted_vals_strict u
  have hedge : ∀ x y : V,
      max (u x - u y) 0 =
        ∑ m ∈ Finset.range (vals.length - 1),
          if vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y) then
            vals.getD (m + 1) 0 - vals.getD m 0
          else 0 := by
    intro x y
    obtain ⟨i, hi, hix⟩ := hex x
    obtain ⟨j, hj, hjy⟩ := hex y
    have hcond : ∀ m ∈ Finset.range (vals.length - 1),
        (vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y)) ↔ (j ≤ m ∧ m < i) := by
      intro m hm
      have hmlt : m < vals.length := by
        rw [Finset.mem_range] at hm; omega
      have hget : vals.getD m 0 = vals[m] := List.getD_eq_getElem _ _ hmlt
      rw [hget, ← hix, ← hjy]
      have h1 : vals[m] < vals[i] ↔ m < i := by
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hstrict i m hi hmlt hgt)
        · exact hstrict m i hmlt hi
      have h2 : ¬ (vals[m] < vals[j]) ↔ j ≤ m := by
        constructor
        · intro hnot
          by_contra hlt
          push Not at hlt
          exact hnot (hstrict m j hmlt hj hlt)
        · intro hle hlt
          rcases eq_or_lt_of_le hle with rfl | hgt
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hstrict j m hj hmlt hgt)
      rw [h1, h2, and_comm]
    have hsum_eq :
        (∑ m ∈ Finset.range (vals.length - 1),
          if vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y) then
            vals.getD (m + 1) 0 - vals.getD m 0
          else 0) =
        ∑ m ∈ (Finset.range (vals.length - 1)).filter (fun m => j ≤ m ∧ m < i),
          (vals.getD (m + 1) 0 - vals.getD m 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases h : vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y)
      · rw [if_pos h, if_pos ((hcond m hm).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hcond m hm).mpr h'))]
    rw [hsum_eq]
    have hfilt : (Finset.range (vals.length - 1)).filter (fun m => j ≤ m ∧ m < i) =
        Finset.Ico j i := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · exact fun h => h.2
      · intro h
        dsimp only [vals] at hi ⊢
        exact ⟨by omega, h⟩
    rw [hfilt]
    rcases le_or_gt i j with hij | hji
    · have huxy : u x ≤ u y := by
        rw [← hix, ← hjy]
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_refl _
        · exact (hstrict i j hi hj hlt).le
      rw [max_eq_right (sub_nonpos.mpr huxy), Finset.Ico_eq_empty (not_lt.mpr hij), Finset.sum_empty]
    · have huxy : u y ≤ u x := by
        rw [← hix, ← hjy]
        exact (hstrict j i hj hi hji).le
      rw [max_eq_left (sub_nonneg.mpr huxy), sum_Ico_getD_sub vals hji.le,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hix, hjy]
  rw [graphTV_eq_sum_pos]
  simp_rw [hedge]
  have hpull : ∀ x y : V,
      (if G.Adj x y then
          ∑ m ∈ Finset.range (vals.length - 1),
            if vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y) then
              vals.getD (m + 1) 0 - vals.getD m 0
            else 0
        else 0) =
      ∑ m ∈ Finset.range (vals.length - 1),
        (vals.getD (m + 1) 0 - vals.getD m 0) *
          (if G.Adj x y ∧ vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y) then (1 : ℝ) else 0) := by
    intro x y
    by_cases hadj : G.Adj x y
    · rw [if_pos hadj]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hc : vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y)
      · rw [if_pos hc, if_pos ⟨hadj, hc⟩, mul_one]
      · rw [if_neg hc, if_neg (fun h => hc h.2), mul_zero]
    · rw [if_neg hadj]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [if_neg (fun h => hadj h.1), mul_zero]
  simp_rw [hpull]
  trans (∑ m ∈ Finset.range (vals.length - 1),
    ∑ x : V, ∑ y : V,
      (vals.getD (m + 1) 0 - vals.getD m 0) *
        (if G.Adj x y ∧ vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y) then (1 : ℝ) else 0))
  · trans (∑ x : V, ∑ m ∈ Finset.range (vals.length - 1), ∑ y : V,
        (vals.getD (m + 1) 0 - vals.getD m 0) *
          (if G.Adj x y ∧ vals.getD m 0 < u x ∧ ¬ (vals.getD m 0 < u y) then (1 : ℝ) else 0))
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [graphPerim_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma graphDiv_ibp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {F : V → V → ℝ}
    (hskew : ∀ x y, F x y = -F y x) (u : V → ℝ) :
    ∑ x : V, u x * graphDiv G F x =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) * F x y else 0 := by
  unfold graphDiv
  have h1 : ∑ x : V, u x * ∑ y : V, (if G.Adj x y then F x y else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then u x * F x y else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have h2 : ∑ x : V, ∑ y : V, (if G.Adj x y then u x * F x y else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then -(u y * F x y) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos ((G.adj_comm x y).mp h), hskew y x]
      ring
    · rw [if_neg h, if_neg (fun h' => h ((G.adj_comm y x).mp h'))]
  have hsum : ∑ x : V, ∑ y : V, (if G.Adj x y then (u x - u y) * F x y else 0) =
      (∑ x : V, ∑ y : V, if G.Adj x y then u x * F x y else 0) +
      (∑ x : V, ∑ y : V, if G.Adj x y then -(u y * F x y) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [h1, hsum, ← h2]
  ring

private lemma graphTV_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    graphTV G (fun v => if v ∈ X then (1 : ℝ) else 0) = graphPerim G X := by
  rw [graphTV_eq_sum_pos, graphPerim_eq_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hadj : G.Adj x y <;> by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;>
    simp [hadj, hx, hy]

private lemma part4_discrete_phuc_torres (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ν : V → ℝ) (M : ℝ)
    (hsum0 : ∑ v : V, ν v = 0) (hM : 0 ≤ M) :
    ((∀ u : V → ℝ, |∑ v : V, u v * ν v| ≤ M * graphTV G u) ↔
      (∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν)) ∧
    ((∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν) ↔
      (∀ X : Finset V, |∑ v ∈ X, ν v| ≤ M * graphPerim G X)) := by
  have hflow_to_bv : (∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν) →
      (∀ u : V → ℝ, |∑ v : V, u v * ν v| ≤ M * graphTV G u) := by
    rintro ⟨F, ⟨hskew, hbd⟩, rfl⟩ u
    rw [graphDiv_ibp G hskew u, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    unfold graphTV
    have hinner : |∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) * F x y else 0| ≤
        M * ∑ x : V, ∑ y : V, if G.Adj x y then |u x - u y| else 0 := by
      calc |∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) * F x y else 0|
          ≤ ∑ x : V, |∑ y : V, if G.Adj x y then (u x - u y) * F x y else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : V, ∑ y : V, |if G.Adj x y then (u x - u y) * F x y else 0| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : V, ∑ y : V, M * (if G.Adj x y then |u x - u y| else 0) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            by_cases h : G.Adj x y
            · rw [if_pos h, if_pos h, abs_mul, mul_comm M]
              exact mul_le_mul_of_nonneg_left (hbd x y h) (abs_nonneg _)
            · simp [h]
        _ = M * ∑ x : V, ∑ y : V, if G.Adj x y then |u x - u y| else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    linarith
  have hbv_to_perim : (∀ u : V → ℝ, |∑ v : V, u v * ν v| ≤ M * graphTV G u) →
      (∀ X : Finset V, |∑ v ∈ X, ν v| ≤ M * graphPerim G X) := by
    intro hbv X
    have h := hbv (fun v => if v ∈ X then (1 : ℝ) else 0)
    rw [graphTV_indicator] at h
    have hsum_ind : ∑ v : V, (if v ∈ X then (1 : ℝ) else 0) * ν v = ∑ v ∈ X, ν v := by
      trans (∑ v : V, if v ∈ X then ν v else 0)
      · refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      · simp
    rwa [hsum_ind] at h
  have hperim_to_bv : (∀ X : Finset V, |∑ v ∈ X, ν v| ≤ M * graphPerim G X) →
      (∀ u : V → ℝ, |∑ v : V, u v * ν v| ≤ M * graphTV G u) := by
    intro hperim u
    rcases isEmpty_or_nonempty V with hE | hNE
    · simp [graphTV]
    · let vals := (Finset.univ.image u).sort (· ≤ ·)
      obtain ⟨hstrict, hex⟩ := sorted_vals_strict u
      have hu_decomp : ∀ v : V,
          u v - vals.getD 0 0 =
            ∑ m ∈ Finset.range (vals.length - 1),
              if vals.getD m 0 < u v then vals.getD (m + 1) 0 - vals.getD m 0 else 0 := by
        intro v
        obtain ⟨i, hi, hiv⟩ := hex v
        have hcond : ∀ m ∈ Finset.range (vals.length - 1), vals.getD m 0 < u v ↔ m < i := by
          intro m hm
          have hmlt : m < vals.length := by rw [Finset.mem_range] at hm; omega
          rw [List.getD_eq_getElem _ _ hmlt, ← hiv]
          constructor
          · intro hlt
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · exact lt_irrefl _ hlt
            · exact lt_asymm hlt (hstrict i m hi hmlt hgt)
          · exact hstrict m i hmlt hi
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (vals.length - 1)).filter (fun m => vals.getD m 0 < u v) =
            Finset.Ico 0 i := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.zero_le, true_and]
          constructor
          · intro ⟨hm, hlt⟩
            exact (hcond m (Finset.mem_range.mpr hm)).mp hlt
          · intro hmi
            have hm : m < vals.length - 1 := by dsimp only [vals] at hi ⊢; omega
            exact ⟨hm, (hcond m (Finset.mem_range.mpr hm)).mpr hmi⟩
        rw [hfilt, sum_Ico_getD_sub vals (Nat.zero_le i), List.getD_eq_getElem _ _ hi, hiv]
      have hlayer : ∑ v : V, u v * ν v =
          ∑ m ∈ Finset.range (vals.length - 1),
            (vals.getD (m + 1) 0 - vals.getD m 0) *
              ∑ v ∈ Finset.univ.filter (fun v => vals.getD m 0 < u v), ν v := by
        have hshift : ∑ v : V, u v * ν v = ∑ v : V, (u v - vals.getD 0 0) * ν v := by
          have h0 : ∑ v : V, vals.getD 0 0 * ν v = 0 := by
            rw [← Finset.mul_sum, hsum0, mul_zero]
          have : ∑ v : V, (u v - vals.getD 0 0) * ν v =
              (∑ v : V, u v * ν v) - ∑ v : V, vals.getD 0 0 * ν v := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => by ring
          linarith
        rw [hshift]
        simp_rw [hu_decomp, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      rw [hlayer, part4_discrete_coarea G u, Finset.mul_sum]
      calc |∑ m ∈ Finset.range (vals.length - 1),
              (vals.getD (m + 1) 0 - vals.getD m 0) *
                ∑ v ∈ Finset.univ.filter (fun v => vals.getD m 0 < u v), ν v|
          ≤ ∑ m ∈ Finset.range (vals.length - 1),
              |(vals.getD (m + 1) 0 - vals.getD m 0) *
                ∑ v ∈ Finset.univ.filter (fun v => vals.getD m 0 < u v), ν v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range (vals.length - 1),
              M * ((vals.getD (m + 1) 0 - vals.getD m 0) *
                graphPerim G (Finset.univ.filter (fun v => vals.getD m 0 < u v))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmlt : m < vals.length := by rw [Finset.mem_range] at hm; omega
            have hm1lt : m + 1 < vals.length := by rw [Finset.mem_range] at hm; omega
            have hstep_pos : 0 ≤ vals.getD (m + 1) 0 - vals.getD m 0 := by
              rw [List.getD_eq_getElem _ _ hmlt, List.getD_eq_getElem _ _ hm1lt]
              linarith [hstrict m (m + 1) hmlt hm1lt (Nat.lt_succ_self m)]
            rw [abs_mul, abs_of_nonneg hstep_pos]
            have hp := hperim (Finset.univ.filter (fun v => vals.getD m 0 < u v))
            have hmul := mul_le_mul_of_nonneg_left hp hstep_pos
            linarith
  have hbv_to_flow : (∀ u : V → ℝ, |∑ v : V, u v * ν v| ≤ M * graphTV G u) →
      (∃ F : V → V → ℝ, IsBoundedFlow G M F ∧ graphDiv G F = ν) := by
    intro hbv
    let S : Set (V → V → ℝ) :=
      {F | (∀ x y, F x y = -F y x) ∧ (∀ x y, |F x y| ≤ M) ∧ (∀ x y, ¬ G.Adj x y → F x y = 0)}
    have hS_conv : Convex ℝ S := by
      intro F₁ hF₁ F₂ hF₂ a b ha hb hab
      refine ⟨fun x y => ?_, fun x y => ?_, fun x y hadj => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF₁.1 x y, hF₂.1 x y]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc |a * F₁ x y + b * F₂ x y|
            ≤ |a * F₁ x y| + |b * F₂ x y| := abs_add_le _ _
          _ = a * |F₁ x y| + b * |F₂ x y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * M + b * M :=
              add_le_add (mul_le_mul_of_nonneg_left (hF₁.2.1 x y) ha)
                (mul_le_mul_of_nonneg_left (hF₂.2.1 x y) hb)
          _ = M := by nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF₁.2.2 x y hadj, hF₂.2.2 x y hadj]
        ring
    have hS_compact : IsCompact S := by
      let box : Set (V → V → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-M) M
      have hbox_compact : IsCompact box :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hS_sub : S ⊆ box := fun F hF x _ y _ => abs_le.mp (hF.2.1 x y)
      have hS_closed : IsClosed S := by
        have h1 : IsClosed {F : V → V → ℝ | ∀ x y, F x y = -F y x} := by
          have : {F : V → V → ℝ | ∀ x y, F x y = -F y x} =
              ⋂ x : V, ⋂ y : V, {F : V → V → ℝ | F x y = -F y x} := by ext F; simp
          rw [this]
          exact isClosed_iInter fun x => isClosed_iInter fun y =>
            isClosed_eq ((continuous_apply y).comp (continuous_apply x))
              (by fun_prop : Continuous fun F : V → V → ℝ => -F y x)
        have h2 : IsClosed {F : V → V → ℝ | ∀ x y, |F x y| ≤ M} := by
          have : {F : V → V → ℝ | ∀ x y, |F x y| ≤ M} =
              ⋂ x : V, ⋂ y : V, {F : V → V → ℝ | |F x y| ≤ M} := by ext F; simp
          rw [this]
          exact isClosed_iInter fun x => isClosed_iInter fun y =>
            isClosed_le ((continuous_apply y).comp (continuous_apply x)).abs continuous_const
        have h3 : IsClosed {F : V → V → ℝ | ∀ x y, ¬ G.Adj x y → F x y = 0} := by
          have : {F : V → V → ℝ | ∀ x y, ¬ G.Adj x y → F x y = 0} =
              ⋂ x : V, ⋂ y : V, ⋂ (_ : ¬ G.Adj x y), {F : V → V → ℝ | F x y = 0} := by
            ext F; simp
          rw [this]
          exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
            isClosed_eq ((continuous_apply y).comp (continuous_apply x)) continuous_const
        exact h1.inter (h2.inter h3)
      exact hbox_compact.of_isClosed_subset hS_closed hS_sub
    let divLin : (V → V → ℝ) →ₗ[ℝ] (V → ℝ) :=
      { toFun := graphDiv G
        map_add' := fun F₁ F₂ => by
          funext x
          unfold graphDiv
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        map_smul' := fun c F => by
          funext x
          unfold graphDiv
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp }
    have hdiv_cont : Continuous (graphDiv G) := by
      rw [continuous_pi_iff]
      intro x
      unfold graphDiv
      refine continuous_finsetSum _ fun y _ => ?_
      by_cases h : G.Adj x y
      · simp only [if_pos h]
        exact (continuous_apply y).comp (continuous_apply x)
      · simp only [if_neg h]
        exact continuous_const
    let K : Set (V → ℝ) := graphDiv G '' S
    have hK_conv : Convex ℝ K := hS_conv.linear_image divLin
    have hK_closed : IsClosed K := (hS_compact.image hdiv_cont).isClosed
    have hν_mem : ν ∈ K := by
      by_contra hν_not
      obtain ⟨f, α, hfK, hfν⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hν_not
      let u : V → ℝ := fun x => f (Pi.single x 1)
      have hf_eq : ∀ w : V → ℝ, f w = ∑ x : V, u x * w x := by
        intro w
        have hw : w = ∑ x : V, w x • Pi.single x (1 : ℝ) := by
          funext y
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
        conv_lhs => rw [hw]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      let Fstar : V → V → ℝ := fun x y => if G.Adj x y then M * Real.sign (u x - u y) else 0
      have hsign_neg : ∀ t : ℝ, Real.sign (-t) = -Real.sign t := fun t => by
        unfold Real.sign
        rcases lt_trichotomy t 0 with h | rfl | h
        · rw [if_neg (by linarith : ¬ (-t < 0)), if_pos (by linarith : 0 < -t), if_pos h]
          norm_num
        · simp
        · rw [if_pos (by linarith : -t < 0), if_neg (by linarith : ¬ (t < 0)), if_pos h]
      have hsign_abs : ∀ t : ℝ, |Real.sign t| ≤ 1 := fun t => by
        unfold Real.sign
        split_ifs <;> norm_num
      have hmul_sign : ∀ t : ℝ, t * Real.sign t = |t| := fun t => by
        unfold Real.sign
        split_ifs with h1 h2
        · rw [abs_of_neg h1]; ring
        · rw [abs_of_pos h2]; ring
        · have ht0 : t = 0 := by linarith
          rw [ht0]; simp
      have hFstar_mem : Fstar ∈ S := by
        refine ⟨fun x y => ?_, fun x y => ?_, fun x y hadj => by simp [Fstar, hadj]⟩
        · dsimp only [Fstar]
          by_cases h : G.Adj x y
          · rw [if_pos h, if_pos ((G.adj_comm x y).mp h), show u y - u x = -(u x - u y) by ring, hsign_neg]
            ring
          · rw [if_neg h, if_neg (fun h' => h ((G.adj_comm y x).mp h')), neg_zero]
        · dsimp only [Fstar]
          by_cases h : G.Adj x y
          · rw [if_pos h, abs_mul, abs_of_nonneg hM]
            calc M * |Real.sign (u x - u y)| ≤ M * 1 :=
                  mul_le_mul_of_nonneg_left (hsign_abs _) hM
              _ = M := mul_one M
          · rw [if_neg h, abs_zero]
            exact hM
      have hpair_star : f (graphDiv G Fstar) = M * graphTV G u := by
        rw [hf_eq, graphDiv_ibp G hFstar_mem.1 u]
        unfold graphTV
        have hsum_eq :
            ∑ x : V, ∑ y : V, (if G.Adj x y then (u x - u y) * Fstar x y else 0) =
            M * ∑ x : V, ∑ y : V, if G.Adj x y then |u x - u y| else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : G.Adj x y
          · simp only [Fstar, if_pos h]
            rw [show (u x - u y) * (M * Real.sign (u x - u y)) =
                M * ((u x - u y) * Real.sign (u x - u y)) by ring, hmul_sign]
          · simp [h]
        rw [hsum_eq]
        ring
      have hlt : M * graphTV G u < f ν := by
        rw [← hpair_star]
        exact lt_trans (hfK (graphDiv G Fstar) ⟨Fstar, hFstar_mem, rfl⟩) hfν
      have hle : f ν ≤ M * graphTV G u := by
        rw [hf_eq]
        exact le_trans (le_abs_self _) (hbv u)
      linarith
    obtain ⟨F, hF_mem, hF_eq⟩ := hν_mem
    exact ⟨F, ⟨hF_mem.1, fun x y _ => hF_mem.2.1 x y⟩, hF_eq⟩
  exact ⟨⟨hbv_to_flow, hflow_to_bv⟩, ⟨fun hf => hbv_to_perim (hflow_to_bv hf),
    fun hp => hbv_to_flow (hperim_to_bv hp)⟩⟩

end OMA.P_mo_391284

theorem OMA.solution : type_of% @OMA.S_mo_391284.main :=
  ⟨⟨OMA.P_mo_391284.part1_phuc_torres_1d, OMA.P_mo_391284.part1_williams_ziemer_1d,
    OMA.P_mo_391284.part1_osc_density⟩,
   OMA.P_mo_391284.part2_phuc_torres_hd,
   OMA.P_mo_391284.part3_williams_ziemer,
   fun _ _ _ G _ => ⟨OMA.P_mo_391284.part4_discrete_coarea G,
     OMA.P_mo_391284.part4_discrete_phuc_torres _ G⟩⟩
