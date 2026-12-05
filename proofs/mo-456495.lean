import OMAStatements.S_mo_456495
import Mathlib

namespace OMA.MO456495Proof

open OMA.S_mo_456495 Filter Topology MeasureTheory

/-! ### 1. Clamping and interval-integral differentiation helpers -/

private def clamp (R u : ℝ) : ℝ := max 0 (min R u)

private lemma continuous_clamp (R : ℝ) : Continuous (clamp R) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp_mem_Icc {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : clamp R u ∈ Set.Icc 0 R :=
  ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩

private lemma clamp_eq_self {R u : ℝ} (hu : u ∈ Set.Icc 0 R) : clamp R u = u := by
  dsimp [clamp]
  rw [min_eq_right hu.2, max_eq_right hu.1]

private lemma integral_clamp_eq {g : ℝ → ℝ} {R s : ℝ} (hs : s ∈ Set.Icc 0 R) :
    ∫ u in (0 : ℝ)..s, g (clamp R u) = ∫ u in (0 : ℝ)..s, g u := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hs.1] at hu
  dsimp only
  rw [clamp_eq_self ⟨hu.1, le_trans hu.2 hs.2⟩]

private lemma continuousOn_integral_of_continuousOn {g : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hg : ContinuousOn g (Set.Icc 0 R)) :
    ContinuousOn (fun s => ∫ u in (0 : ℝ)..s, g u) (Set.Icc 0 R) := by
  have hg' : Continuous (fun u => g (clamp R u)) :=
    hg.comp_continuous (continuous_clamp R) (clamp_mem_Icc hR)
  have hF : Continuous (fun s => ∫ u in (0 : ℝ)..s, g (clamp R u)) := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    exact (intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable 0 s)
      (hg'.stronglyMeasurableAtFilter _ _) hg'.continuousAt).continuousAt
  refine hF.continuousOn.congr fun s hs => ?_
  exact (integral_clamp_eq hs).symm

private lemma hasDerivWithinAt_of_eq_integral {f g : ℝ → ℝ} {c R t : ℝ}
    (hR : 0 ≤ R) (hg : ContinuousOn g (Set.Icc 0 R))
    (ht : t ∈ Set.Ico 0 R)
    (hfg : ∀ s ∈ Set.Icc 0 R, f s = c + ∫ u in (0 : ℝ)..s, g u) :
    HasDerivWithinAt f (g t) (Set.Ico 0 1) t := by
  let g' : ℝ → ℝ := fun u => g (clamp R u)
  have hg' : Continuous g' :=
    hg.comp_continuous (continuous_clamp R) (clamp_mem_Icc hR)
  let F : ℝ → ℝ := fun s => c + ∫ u in (0 : ℝ)..s, g' u
  have hF_deriv : HasDerivAt F (g' t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable 0 t)
      (hg'.stronglyMeasurableAtFilter _ _) hg'.continuousAt
    exact h1.const_add c
  have hgt : g' t = g t := by
    dsimp [g']
    rw [clamp_eq_self ⟨ht.1, ht.2.le⟩]
  rw [hgt] at hF_deriv
  have hF_within : HasDerivWithinAt F (g t) (Set.Ico 0 1) t := hF_deriv.hasDerivWithinAt
  have heq : f =ᶠ[𝓝[Set.Ico 0 1] t] F := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ico (0 : ℝ) 1) (Iio_mem_nhds ht.2)] with s hs
    have hs_Icc : s ∈ Set.Icc 0 R := ⟨hs.1.1, hs.2.le⟩
    rw [hfg s hs_Icc]
    dsimp [F, g']
    rw [integral_clamp_eq hs_Icc]
  have hft : f t = F t := by
    have ht_Icc : t ∈ Set.Icc 0 R := ⟨ht.1, ht.2.le⟩
    rw [hfg t ht_Icc]
    dsimp [F, g']
    rw [integral_clamp_eq ht_Icc]
  exact hF_within.congr_of_eventuallyEq heq hft

/-! ### 2. Existence of a global solution on `[0, 1)` via Picard series -/

private noncomputable def qfun (C t : ℝ) : ℝ := -potential C t

private lemma continuousOn_qfun (C : ℝ) {R : ℝ} (hR1 : R < 1) :
    ContinuousOn (qfun C) (Set.Icc 0 R) := by
  unfold qfun potential
  refine ContinuousOn.neg ?_
  refine continuousOn_const.sub ?_
  refine (continuousOn_const.mul continuousOn_id).div ?_ ?_
  · exact (continuousOn_const.sub continuousOn_id).pow 2
  · intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    exact pow_ne_zero 2 h1.ne'

private noncomputable def picardB (C R : ℝ) : ℝ :=
  max 1 (4 * Real.pi ^ 2 + |C| * R / (1 - R) ^ 2)

private lemma one_le_picardB (C R : ℝ) : 1 ≤ picardB C R :=
  le_max_left _ _

private lemma abs_qfun_le (C : ℝ) {R : ℝ} (hR1 : R < 1) {t : ℝ} (ht : t ∈ Set.Icc 0 R) :
    |qfun C t| ≤ picardB C R := by
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hsq : (1 - R) ^ 2 ≤ (1 - t) ^ 2 := by
    have : 1 - R ≤ 1 - t := by linarith [ht.2]
    nlinarith
  have hq_eq : qfun C t = C * t / (1 - t) ^ 2 - 4 * Real.pi ^ 2 := by
    unfold qfun potential
    ring
  have hterm : |C * t / (1 - t) ^ 2| ≤ |C| * R / (1 - R) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sq_nonneg (1 - t))]
    have hR0 : 0 ≤ R := le_trans ht.1 ht.2
    have hnum : |C| * t ≤ |C| * R := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg C)
    exact div_le_div₀ (mul_nonneg (abs_nonneg C) hR0) hnum (sq_pos_of_pos h1R) hsq
  calc |qfun C t|
      = |C * t / (1 - t) ^ 2 + -(4 * Real.pi ^ 2)| := by rw [hq_eq, sub_eq_add_neg]
    _ ≤ |C * t / (1 - t) ^ 2| + |-(4 * Real.pi ^ 2)| := abs_add_le _ _
    _ = |C * t / (1 - t) ^ 2| + 4 * Real.pi ^ 2 := by
        congr 1
        rw [abs_neg, abs_of_nonneg (by positivity)]
    _ ≤ |C| * R / (1 - R) ^ 2 + 4 * Real.pi ^ 2 := add_le_add hterm le_rfl
    _ = 4 * Real.pi ^ 2 + |C| * R / (1 - R) ^ 2 := add_comm _ _
    _ ≤ picardB C R := le_max_right _ _

private noncomputable def picardXV (C : ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (0, 1)
  | k + 1, s =>
    (∫ t in (0 : ℝ)..s, (picardXV C k t).2,
     ∫ t in (0 : ℝ)..s, qfun C t * (picardXV C k t).1)

private noncomputable def picardX (C : ℝ) (k : ℕ) (s : ℝ) : ℝ := (picardXV C k s).1
private noncomputable def picardV (C : ℝ) (k : ℕ) (s : ℝ) : ℝ := (picardXV C k s).2

private lemma picardX_zero (C s : ℝ) : picardX C 0 s = 0 := rfl
private lemma picardV_zero (C s : ℝ) : picardV C 0 s = 1 := rfl

private lemma picardX_succ (C : ℝ) (k : ℕ) (s : ℝ) :
    picardX C (k + 1) s = ∫ t in (0 : ℝ)..s, picardV C k t := rfl

private lemma picardV_succ (C : ℝ) (k : ℕ) (s : ℝ) :
    picardV C (k + 1) s = ∫ t in (0 : ℝ)..s, qfun C t * picardX C k t := rfl

private lemma continuousOn_picardXV (C : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∀ k, ContinuousOn (picardX C k) (Set.Icc 0 R) ∧ ContinuousOn (picardV C k) (Set.Icc 0 R) := by
  intro k
  induction k with
  | zero =>
    exact ⟨continuousOn_const, continuousOn_const⟩
  | succ k ih =>
    constructor
    · exact continuousOn_integral_of_continuousOn hR0 ih.2
    · exact continuousOn_integral_of_continuousOn hR0 ((continuousOn_qfun C hR1).mul ih.1)

private lemma integral_pow_div_factorial (b : ℝ) (k : ℕ) (s : ℝ) :
    b * ∫ t in (0 : ℝ)..s, (b * t) ^ k / (k.factorial : ℝ) =
      (b * s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hfun : (fun t => (b * t) ^ k / (k.factorial : ℝ)) =
      fun t => (b ^ k / (k.factorial : ℝ)) * t ^ k := by
    ext t
    rw [mul_pow]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ, pow_succ]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hk1]

private lemma abs_picardXV_le (C : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∀ k, ∀ s ∈ Set.Icc 0 R,
      |picardX C k s| ≤ (picardB C R * s) ^ k / (k.factorial : ℝ) ∧
      |picardV C k s| ≤ (picardB C R * s) ^ k / (k.factorial : ℝ) := by
  intro k
  have hb1 : 1 ≤ picardB C R := one_le_picardB C R
  have hb0 : 0 ≤ picardB C R := by linarith
  induction k with
  | zero =>
    intro s _
    simp [picardX_zero, picardV_zero]
  | succ k ih =>
    intro s hs
    have hcontX := (continuousOn_picardXV C hR0 hR1 k).1
    have hcontV := (continuousOn_picardXV C hR0 hR1 k).2
    have hsub : Set.Icc 0 s ⊆ Set.Icc 0 R := Set.Icc_subset_Icc_right hs.2
    have hpow_cont : Continuous (fun t => (picardB C R * t) ^ k / (k.factorial : ℝ)) := by
      fun_prop
    have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..s, (picardB C R * t) ^ k / (k.factorial : ℝ) := by
      apply intervalIntegral.integral_nonneg hs.1
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      positivity
    constructor
    · rw [picardX_succ]
      calc |∫ t in (0 : ℝ)..s, picardV C k t|
          ≤ ∫ t in (0 : ℝ)..s, |picardV C k t| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm hs.1 (f := picardV C k)
        _ ≤ ∫ t in (0 : ℝ)..s, (picardB C R * t) ^ k / (k.factorial : ℝ) := by
            apply intervalIntegral.integral_mono_on hs.1
            · exact (hcontV.mono hsub).abs.intervalIntegrable_of_Icc hs.1
            · exact hpow_cont.intervalIntegrable 0 s
            · intro t ht
              exact (ih t (hsub ht)).2
        _ ≤ picardB C R * ∫ t in (0 : ℝ)..s, (picardB C R * t) ^ k / (k.factorial : ℝ) := by
            nlinarith
        _ = (picardB C R * s) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
            integral_pow_div_factorial (picardB C R) k s
    · rw [picardV_succ]
      calc |∫ t in (0 : ℝ)..s, qfun C t * picardX C k t|
          ≤ ∫ t in (0 : ℝ)..s, |qfun C t * picardX C k t| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm hs.1
                (f := fun t => qfun C t * picardX C k t)
        _ ≤ ∫ t in (0 : ℝ)..s, picardB C R * ((picardB C R * t) ^ k / (k.factorial : ℝ)) := by
            apply intervalIntegral.integral_mono_on hs.1
            · exact (((continuousOn_qfun C hR1).mul hcontX).mono hsub).abs.intervalIntegrable_of_Icc hs.1
            · exact (continuous_const.mul hpow_cont).intervalIntegrable 0 s
            · intro t ht
              rw [abs_mul]
              exact mul_le_mul (abs_qfun_le C hR1 (hsub ht)) (ih t (hsub ht)).1
                (abs_nonneg _) hb0
        _ = picardB C R * ∫ t in (0 : ℝ)..s, (picardB C R * t) ^ k / (k.factorial : ℝ) :=
            intervalIntegral.integral_const_mul _ _
        _ = (picardB C R * s) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
            integral_pow_div_factorial (picardB C R) k s

private lemma abs_picardXV_le_R (C : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 R) :
    |picardX C k s| ≤ (picardB C R * R) ^ k / (k.factorial : ℝ) ∧
    |picardV C k s| ≤ (picardB C R * R) ^ k / (k.factorial : ℝ) := by
  have hb0 : 0 ≤ picardB C R := by linarith [one_le_picardB C R]
  have hmono : (picardB C R * s) ^ k / (k.factorial : ℝ) ≤
      (picardB C R * R) ^ k / (k.factorial : ℝ) := by
    have hmul : picardB C R * s ≤ picardB C R * R := mul_le_mul_of_nonneg_left hs.2 hb0
    have hpow : (picardB C R * s) ^ k ≤ (picardB C R * R) ^ k :=
      pow_le_pow_left₀ (mul_nonneg hb0 hs.1) hmul k
    exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  exact ⟨le_trans (abs_picardXV_le C hR0 hR1 k s hs).1 hmono,
    le_trans (abs_picardXV_le C hR0 hR1 k s hs).2 hmono⟩

private noncomputable def solX (C s : ℝ) : ℝ := ∑' k, picardX C k s
private noncomputable def solV (C s : ℝ) : ℝ := ∑' k, picardV C k s

private lemma solX_zero (C : ℝ) : solX C 0 = 0 := by
  dsimp [solX]
  have h : ∀ k ≠ 0, picardX C k 0 = 0 := by
    intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => simp [picardX_succ]
  rw [tsum_eq_single 0 h, picardX_zero]

private lemma solV_zero (C : ℝ) : solV C 0 = 1 := by
  dsimp [solV]
  have h : ∀ k ≠ 0, picardV C k 0 = 0 := by
    intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => simp [picardV_succ]
  rw [tsum_eq_single 0 h, picardV_zero]

private lemma continuousOn_solX (C : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ContinuousOn (solX C) (Set.Icc 0 R) := by
  apply continuousOn_tsum (u := fun k => (picardB C R * R) ^ k / (k.factorial : ℝ))
  · intro k
    exact (continuousOn_picardXV C hR0 hR1 k).1
  · exact Real.summable_pow_div_factorial (picardB C R * R)
  · intro k s hs
    rw [Real.norm_eq_abs]
    exact (abs_picardXV_le_R C hR0 hR1 k hs).1

private lemma continuousOn_solV (C : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ContinuousOn (solV C) (Set.Icc 0 R) := by
  apply continuousOn_tsum (u := fun k => (picardB C R * R) ^ k / (k.factorial : ℝ))
  · intro k
    exact (continuousOn_picardXV C hR0 hR1 k).2
  · exact Real.summable_pow_div_factorial (picardB C R * R)
  · intro k s hs
    rw [Real.norm_eq_abs]
    exact (abs_picardXV_le_R C hR0 hR1 k hs).2

private lemma solX_eq_integral (C : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 R) :
    solX C s = 0 + ∫ u in (0 : ℝ)..s, solV C u := by
  have hsumX : Summable (fun k => picardX C k s) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial (picardB C R * R)) fun k => by
      rw [Real.norm_eq_abs]
      exact (abs_picardXV_le_R C hR0 hR1 k hs).1
  have hcontVk : ∀ k, Continuous (fun u => picardV C k (clamp R u)) := fun k =>
    (continuousOn_picardXV C hR0 hR1 k).2.comp_continuous (continuous_clamp R) (clamp_mem_Icc hR0)
  have hhasSum : HasSum (fun k => ∫ u in (0 : ℝ)..s, picardV C k (clamp R u))
      (∫ u in (0 : ℝ)..s, solV C (clamp R u)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (picardB C R * R) ^ k / (k.factorial : ℝ))
      (fun k => (hcontVk k).aestronglyMeasurable)
      ?_ ?_ intervalIntegrable_const ?_
    · intro k
      refine ae_of_all _ fun u _ => ?_
      rw [Real.norm_eq_abs]
      exact (abs_picardXV_le_R C hR0 hR1 k (clamp_mem_Icc hR0 u)).2
    · exact ae_of_all _ fun _ _ => Real.summable_pow_div_factorial (picardB C R * R)
    · refine ae_of_all _ fun u _ => ?_
      exact Summable.hasSum <|
        Summable.of_norm_bounded (Real.summable_pow_div_factorial (picardB C R * R)) fun k => by
          rw [Real.norm_eq_abs]
          exact (abs_picardXV_le_R C hR0 hR1 k (clamp_mem_Icc hR0 u)).2
  have htsum : ∫ u in (0 : ℝ)..s, solV C u = ∑' k, picardX C (k + 1) s := by
    rw [← integral_clamp_eq hs, ← hhasSum.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [picardX_succ, integral_clamp_eq hs]
  dsimp [solX]
  rw [hsumX.tsum_eq_zero_add, picardX_zero, htsum]

private lemma solV_eq_integral (C : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 R) :
    solV C s = 1 + ∫ u in (0 : ℝ)..s, qfun C u * solX C u := by
  have hb0 : 0 ≤ picardB C R := by linarith [one_le_picardB C R]
  have hsumV : Summable (fun k => picardV C k s) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial (picardB C R * R)) fun k => by
      rw [Real.norm_eq_abs]
      exact (abs_picardXV_le_R C hR0 hR1 k hs).2
  have hcontQ : Continuous (fun u => qfun C (clamp R u)) :=
    (continuousOn_qfun C hR1).comp_continuous (continuous_clamp R) (clamp_mem_Icc hR0)
  have hcontXk : ∀ k, Continuous (fun u => picardX C k (clamp R u)) := fun k =>
    (continuousOn_picardXV C hR0 hR1 k).1.comp_continuous (continuous_clamp R) (clamp_mem_Icc hR0)
  have hbound_sum : Summable (fun k => picardB C R * ((picardB C R * R) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (picardB C R * R)).mul_left (picardB C R)
  have hhasSum : HasSum
      (fun k => ∫ u in (0 : ℝ)..s, qfun C (clamp R u) * picardX C k (clamp R u))
      (∫ u in (0 : ℝ)..s, qfun C (clamp R u) * solX C (clamp R u)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => picardB C R * ((picardB C R * R) ^ k / (k.factorial : ℝ)))
      (fun k => (hcontQ.mul (hcontXk k)).aestronglyMeasurable)
      ?_ ?_ intervalIntegrable_const ?_
    · intro k
      refine ae_of_all _ fun u _ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_qfun_le C hR1 (clamp_mem_Icc hR0 u))
        (abs_picardXV_le_R C hR0 hR1 k (clamp_mem_Icc hR0 u)).1 (abs_nonneg _) hb0
    · exact ae_of_all _ fun _ _ => hbound_sum
    · refine ae_of_all _ fun u _ => ?_
      have hXsum : Summable (fun k => picardX C k (clamp R u)) :=
        Summable.of_norm_bounded (Real.summable_pow_div_factorial (picardB C R * R)) fun k => by
          rw [Real.norm_eq_abs]
          exact (abs_picardXV_le_R C hR0 hR1 k (clamp_mem_Icc hR0 u)).1
      exact hXsum.hasSum.mul_left (qfun C (clamp R u))
  have htsum : ∫ u in (0 : ℝ)..s, qfun C u * solX C u = ∑' k, picardV C (k + 1) s := by
    have hcl : ∫ u in (0 : ℝ)..s, qfun C (clamp R u) * solX C (clamp R u) =
        ∫ u in (0 : ℝ)..s, qfun C u * solX C u :=
      integral_clamp_eq (g := fun u => qfun C u * solX C u) hs
    rw [← hcl, ← hhasSum.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [picardV_succ]
    exact integral_clamp_eq (g := fun u => qfun C u * picardX C k u) hs
  dsimp [solV]
  rw [hsumV.tsum_eq_zero_add, picardV_zero, htsum]

private lemma exists_solution (C : ℝ) : ∃ x v : ℝ → ℝ, IsSolution C x v := by
  refine ⟨solX C, solV C, solX_zero C, solV_zero C, ?_⟩
  intro t ht
  let R : ℝ := (1 + t) / 2
  have hR0 : 0 ≤ R := by dsimp [R]; linarith [ht.1]
  have hR1 : R < 1 := by dsimp [R]; linarith [ht.2]
  have htR : t ∈ Set.Ico 0 R := ⟨ht.1, by dsimp [R]; linarith [ht.2]⟩
  constructor
  · exact hasDerivWithinAt_of_eq_integral hR0 (continuousOn_solV C hR0 hR1) htR
      (fun s hs => solX_eq_integral C hR0 hR1 hs)
  · exact hasDerivWithinAt_of_eq_integral hR0
      ((continuousOn_qfun C hR1).mul (continuousOn_solX C hR0 hR1)) htR
      (fun s hs => solV_eq_integral C hR0 hR1 hs)

/-! ### 3. Positivity of every solution for `C > 9 * π ^ 2` -/

private lemma solution_continuousOn {C : ℝ} {x v : ℝ → ℝ} (hsol : IsSolution C x v) :
    ContinuousOn x (Set.Ico 0 1) ∧ ContinuousOn v (Set.Ico 0 1) :=
  ⟨fun t ht => (hsol.2.2 t ht).1.continuousWithinAt,
   fun t ht => (hsol.2.2 t ht).2.continuousWithinAt⟩

private lemma solution_hasDerivAt {C : ℝ} {x v : ℝ → ℝ} (hsol : IsSolution C x v)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt x (v t) t ∧ HasDerivAt v (-potential C t * x t) t := by
  have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝 t := Ico_mem_nhds ht.1 ht.2
  have h := hsol.2.2 t ⟨ht.1.le, ht.2⟩
  exact ⟨h.1.hasDerivAt hmem, h.2.hasDerivAt hmem⟩

private lemma solution_pos_near_zero {C : ℝ} {x v : ℝ → ℝ} (hsol : IsSolution C x v) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ t ∈ Set.Ioo 0 δ, 0 < x t := by
  have hx0 : HasDerivWithinAt x 1 (Set.Ico 0 1) 0 := by
    have h := (hsol.2.2 0 ⟨le_rfl, zero_lt_one⟩).1
    rwa [hsol.2.1] at h
  have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hx0)
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds zero_lt_one
  have hev : {t | 0 < slope x 0 t} ∈ 𝓝[Set.Ico (0 : ℝ) 1 \ {0}] 0 := htend.eventually hmem
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro t ht
  have htε : t < ε := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht1 : t < 1 := by linarith [lt_of_lt_of_le ht.2 (min_le_right ε (1 / 4))]
  have hdist : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact htε
  have ht_set : t ∈ Set.Ico (0 : ℝ) 1 \ {0} := ⟨⟨ht.1.le, ht1⟩, ht.1.ne'⟩
  have hslope : 0 < slope x 0 t := hball ⟨hdist, ht_set⟩
  rw [slope_def_field, hsol.1, sub_zero, sub_zero] at hslope
  exact (div_pos_iff_of_pos_right ht.1).mp hslope

private noncomputable def cmpY (t : ℝ) : ℝ := Real.sin (2 * Real.pi * t) / (2 * Real.pi)
private noncomputable def cmpY' (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t)

private lemma hasDerivAt_cmpY (t : ℝ) : HasDerivAt cmpY (cmpY' t) t := by
  have hlin : HasDerivAt (fun s => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  exact (hsin.div_const (2 * Real.pi)).congr_deriv (by
    dsimp [cmpY']
    field_simp [hpi])

private lemma hasDerivAt_cmpY' (t : ℝ) : HasDerivAt cmpY' (-4 * Real.pi ^ 2 * cmpY t) t := by
  have hlin : HasDerivAt (fun s => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  exact hcos.congr_deriv (by
    dsimp [cmpY]
    field_simp [hpi]
    ring)

private lemma cmpY_pos {t : ℝ} (ht : t ∈ Set.Ioc 0 (1 / 4)) : 0 < cmpY t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin (2 * Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1]) (by nlinarith [ht.2])
  exact div_pos hsin (by positivity)

private lemma solution_pos_on_Ioc_quarter {C : ℝ} (hC : 0 < C) {x v : ℝ → ℝ}
    (hsol : IsSolution C x v) :
    (∀ t ∈ Set.Ioc 0 (1 / 4), 0 < x t) ∧ 0 ≤ v (1 / 4) := by
  let W : ℝ → ℝ := fun t => v t * cmpY t - x t * cmpY' t
  have hcont := solution_continuousOn hsol
  have hW_cont : ContinuousOn W (Set.Ico 0 1) := by
    have hY : Continuous cmpY := by unfold cmpY; fun_prop
    have hY' : Continuous cmpY' := by unfold cmpY'; fun_prop
    exact (hcont.2.mul hY.continuousOn).sub (hcont.1.mul hY'.continuousOn)
  have hW0 : W 0 = 0 := by
    simp [W, cmpY, cmpY', hsol.1, hsol.2.1]
  have hW_deriv : ∀ t ∈ Set.Ioo 0 1,
      HasDerivAt W ((C * t / (1 - t) ^ 2) * x t * cmpY t) t := by
    intro t ht
    have hd := solution_hasDerivAt hsol ht
    have h1 := hd.2.mul (hasDerivAt_cmpY t)
    have h2 := hd.1.mul (hasDerivAt_cmpY' t)
    exact (h1.sub h2).congr_deriv (by
      unfold potential
      ring)
  have hx_pos : ∀ t ∈ Set.Ioc 0 (1 / 4), 0 < x t := by
    by_contra h
    push Not at h
    obtain ⟨t₀, ht₀, hxt₀⟩ := h
    obtain ⟨δ, hδ_pos, hδ_le, hδ_pos_x⟩ := solution_pos_near_zero hsol
    have ht₀_ge : δ ≤ t₀ := by
      by_contra hlt
      push Not at hlt
      linarith [hδ_pos_x t₀ ⟨ht₀.1, hlt⟩]
    let S : Set ℝ := Set.Icc (δ / 2) (1 / 4) ∩ x ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty := ⟨t₀, ⟨by linarith, ht₀.2⟩, hxt₀⟩
    have hIcc_sub : Set.Icc (δ / 2) (1 / 4) ⊆ Set.Ico 0 1 := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hS_closed : IsClosed S :=
      (hcont.1.mono hIcc_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_compact.sInf_mem hS_ne
    have ht₁_pos : 0 < t₁ := by linarith [ht₁_mem.1.1]
    have ht₁_le : t₁ ≤ 1 / 4 := ht₁_mem.1.2
    have hxt₁_le : x t₁ ≤ 0 := ht₁_mem.2
    have hx_pos_lt : ∀ t ∈ Set.Ioo 0 t₁, 0 < x t := by
      intro t ht
      by_cases htd : t < δ
      · exact hδ_pos_x t ⟨ht.1, htd⟩
      · push Not at htd
        by_contra hle
        push Not at hle
        have htS : t ∈ S := ⟨⟨by linarith, le_trans ht.2.le ht₁_le⟩, hle⟩
        have := csInf_le hS_compact.bddBelow htS
        linarith [ht.2]
    have ht₁_Ioo : t₁ ∈ Set.Ioo 0 1 := ⟨ht₁_pos, by linarith⟩
    have hxt₁_eq : x t₁ = 0 := by
      apply le_antisymm hxt₁_le
      have hcont_t₁ : ContinuousAt x t₁ :=
        (solution_hasDerivAt hsol ht₁_Ioo).1.continuousAt
      have htend : Tendsto x (𝓝[<] t₁) (𝓝 (x t₁)) :=
        hcont_t₁.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] t₁, 0 ≤ x t := by
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht
        exact (hx_pos_lt t ht).le
      exact ge_of_tendsto htend hev
    have hvt₁_le : v t₁ ≤ 0 := by
      have hderiv := (solution_hasDerivAt hsol ht₁_Ioo).1
      have htend : Tendsto (slope x t₁) (𝓝[<] t₁) (𝓝 (v t₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono t₁ fun s hs => ne_of_lt hs)
      have hev : ∀ᶠ t in 𝓝[<] t₁, slope x t₁ t ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht
        rw [slope_def_field, hxt₁_eq, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hx_pos_lt t ht).le (sub_nonpos.mpr ht.2.le)
      exact le_of_tendsto htend hev
    have hIcc_t₁ : Set.Icc 0 t₁ ⊆ Set.Ico 0 1 := fun s hs =>
      ⟨hs.1, by linarith [hs.2]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W
      (fun t => (C * t / (1 - t) ^ 2) * x t * cmpY t) ht₁_pos
      (hW_cont.mono hIcc_t₁)
      (fun t ht => hW_deriv t ⟨ht.1, by linarith [ht.2]⟩)
    have hc_pos_prod : 0 < (C * c / (1 - c) ^ 2) * x c * cmpY c := by
      have h1c : 0 < 1 - c := by linarith [hc.2]
      have hfrac : 0 < C * c / (1 - c) ^ 2 := div_pos (mul_pos hC hc.1) (sq_pos_of_pos h1c)
      exact mul_pos (mul_pos hfrac (hx_pos_lt c hc)) (cmpY_pos ⟨hc.1, le_trans hc.2.le ht₁_le⟩)
    have hWt₁_pos : 0 < W t₁ := by
      rw [hW0, sub_zero, sub_zero] at hslope
      have hdiv : 0 < W t₁ / t₁ := hslope ▸ hc_pos_prod
      exact (div_pos_iff_of_pos_right ht₁_pos).mp hdiv
    have hWt₁_le : W t₁ ≤ 0 := by
      dsimp [W]
      rw [hxt₁_eq, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hvt₁_le (cmpY_pos ⟨ht₁_pos, ht₁_le⟩).le
    linarith
  refine ⟨hx_pos, ?_⟩
  have hIcc_q : Set.Icc (0 : ℝ) (1 / 4) ⊆ Set.Ico 0 1 := fun s hs =>
    ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W
    (fun t => (C * t / (1 - t) ^ 2) * x t * cmpY t) (by norm_num : (0 : ℝ) < 1 / 4)
    (hW_cont.mono hIcc_q)
    (fun t ht => hW_deriv t ⟨ht.1, by linarith [ht.2]⟩)
  have hc_pos_prod : 0 < (C * c / (1 - c) ^ 2) * x c * cmpY c := by
    have h1c : 0 < 1 - c := by linarith [hc.2]
    have hfrac : 0 < C * c / (1 - c) ^ 2 := div_pos (mul_pos hC hc.1) (sq_pos_of_pos h1c)
    exact mul_pos (mul_pos hfrac (hx_pos c ⟨hc.1, hc.2.le⟩)) (cmpY_pos ⟨hc.1, hc.2.le⟩)
  have hWq_pos : 0 < W (1 / 4) := by
    rw [hW0, sub_zero, sub_zero] at hslope
    have hdiv : 0 < W (1 / 4) / (1 / 4) := hslope ▸ hc_pos_prod
    exact (div_pos_iff_of_pos_right (by norm_num)).mp hdiv
  have hY'_q : cmpY' (1 / 4) = 0 := by
    dsimp [cmpY']
    have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
  have hY_q_pos : 0 < cmpY (1 / 4) := cmpY_pos ⟨by norm_num, le_rfl⟩
  have hWq_eq : W (1 / 4) = v (1 / 4) * cmpY (1 / 4) := by
    dsimp [W]
    rw [hY'_q, mul_zero, sub_zero]
  rw [hWq_eq] at hWq_pos
  exact (pos_of_mul_pos_left hWq_pos hY_q_pos.le).le

private lemma neg_potential_pos_on_Ico {C t : ℝ} (hC : 9 * Real.pi ^ 2 < C)
    (ht : t ∈ Set.Ico (1 / 4 : ℝ) 1) : 0 < -potential C t := by
  unfold potential
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hsq_pos : 0 < (1 - t) ^ 2 := sq_pos_of_pos h1t
  have hpoly : 4 * (1 - t) ^ 2 ≤ 9 * t := by
    have h1 : 0 ≤ 4 * t - 1 := by linarith [ht.1]
    have h2 : 0 ≤ 4 - t := by linarith [ht.2]
    nlinarith
  have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hCt : 4 * Real.pi ^ 2 * (1 - t) ^ 2 < C * t := by
    have h1 : 4 * Real.pi ^ 2 * (1 - t) ^ 2 ≤ 9 * Real.pi ^ 2 * t := by nlinarith
    have h2 : 9 * Real.pi ^ 2 * t < C * t := mul_lt_mul_of_pos_right hC (by linarith [ht.1])
    linarith
  have hdiv : 4 * Real.pi ^ 2 < C * t / (1 - t) ^ 2 :=
    (lt_div_iff₀ hsq_pos).mpr hCt
  linarith

private lemma solution_pos_on_Ioo_quarter {C : ℝ} (hC : 9 * Real.pi ^ 2 < C) {x v : ℝ → ℝ}
    (hsol : IsSolution C x v) (hxq : 0 < x (1 / 4)) (hvq : 0 ≤ v (1 / 4)) :
    ∀ t ∈ Set.Ioo (1 / 4 : ℝ) 1, 0 < x t := by
  have hcont := solution_continuousOn hsol
  by_contra h
  push Not at h
  obtain ⟨t₀, ht₀, hxt₀⟩ := h
  let S : Set ℝ := Set.Icc (1 / 4 : ℝ) t₀ ∩ x ⁻¹' Set.Iic 0
  have hS_ne : S.Nonempty := ⟨t₀, ⟨ht₀.1.le, le_rfl⟩, hxt₀⟩
  have hIcc_sub : Set.Icc (1 / 4 : ℝ) t₀ ⊆ Set.Ico 0 1 := fun s hs =>
    ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 ht₀.2⟩
  have hS_closed : IsClosed S :=
    (hcont.1.mono hIcc_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  let t₂ : ℝ := sInf S
  have ht₂_mem : t₂ ∈ S := hS_compact.sInf_mem hS_ne
  have ht₂_gt : (1 / 4 : ℝ) < t₂ := by
    rcases eq_or_lt_of_le ht₂_mem.1.1 with heq | hlt
    · exfalso
      have : x (1 / 4) ≤ 0 := heq ▸ ht₂_mem.2
      linarith
    · exact hlt
  have ht₂_le : t₂ ≤ t₀ := ht₂_mem.1.2
  have hx_pos_lt : ∀ t ∈ Set.Ioo (1 / 4 : ℝ) t₂, 0 < x t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht.1.le, le_trans ht.2.le ht₂_le⟩, hle⟩
    have := csInf_le hS_compact.bddBelow htS
    linarith [ht.2]
  have hv_pos_lt : ∀ t ∈ Set.Ioo (1 / 4 : ℝ) t₂, 0 < v t := by
    intro t ht
    have hsub : Set.Icc (1 / 4 : ℝ) t ⊆ Set.Ico 0 1 := fun s hs =>
      ⟨by linarith [hs.1], lt_of_le_of_lt (le_trans hs.2 (le_trans ht.2.le ht₂_le)) ht₀.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v
      (fun s => -potential C s * x s) ht.1
      (hcont.2.mono hsub)
      (fun s hs => (solution_hasDerivAt hsol
        ⟨by linarith [hs.1],
          lt_trans hs.2 (lt_trans ht.2 (lt_of_le_of_lt ht₂_le ht₀.2))⟩).2)
    have hc_Ico : c ∈ Set.Ico (1 / 4 : ℝ) 1 :=
      ⟨hc.1.le, lt_trans hc.2 (lt_trans ht.2 (lt_of_le_of_lt ht₂_le ht₀.2))⟩
    have hc_Ioo : c ∈ Set.Ioo (1 / 4 : ℝ) t₂ := ⟨hc.1, lt_trans hc.2 ht.2⟩
    have hprod : 0 < -potential C c * x c :=
      mul_pos (neg_potential_pos_on_Ico hC hc_Ico) (hx_pos_lt c hc_Ioo)
    have hdiv : 0 < (v t - v (1 / 4)) / (t - 1 / 4) := hslope ▸ hprod
    have hsub_pos : 0 < v t - v (1 / 4) :=
      (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp hdiv
    linarith
  have hsub₂ : Set.Icc (1 / 4 : ℝ) t₂ ⊆ Set.Ico 0 1 := fun s hs =>
    ⟨by linarith [hs.1], lt_of_le_of_lt (le_trans hs.2 ht₂_le) ht₀.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x v ht₂_gt
    (hcont.1.mono hsub₂)
    (fun s hs => (solution_hasDerivAt hsol
      ⟨by linarith [hs.1], lt_trans hs.2 (lt_of_le_of_lt ht₂_le ht₀.2)⟩).1)
  have hdiv : 0 < (x t₂ - x (1 / 4)) / (t₂ - 1 / 4) := hslope ▸ (hv_pos_lt c hc)
  have hsub_pos : 0 < x t₂ - x (1 / 4) :=
    (div_pos_iff_of_pos_right (sub_pos.mpr ht₂_gt)).mp hdiv
  have hxt₂ : x t₂ ≤ 0 := ht₂_mem.2
  linarith

theorem main_proof :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ < C →
      (∃ x v : ℝ → ℝ, IsSolution C x v) ∧
      ∀ x v : ℝ → ℝ, IsSolution C x v →
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < x t := by
  refine ⟨9 * Real.pi ^ 2, by positivity, ?_⟩
  intro C hC
  have hC_pos : 0 < C := lt_trans (by positivity) hC
  refine ⟨exists_solution C, ?_⟩
  intro x v hsol t ht
  have ⟨hx_left, hv_q⟩ := solution_pos_on_Ioc_quarter hC_pos hsol
  by_cases hle : t ≤ 1 / 4
  · exact hx_left t ⟨ht.1, hle⟩
  · push Not at hle
    exact solution_pos_on_Ioo_quarter hC hsol (hx_left (1 / 4) ⟨by norm_num, le_rfl⟩) hv_q
      t ⟨hle, ht.2⟩

end OMA.MO456495Proof

theorem OMA.solution : type_of% @OMA.S_mo_456495.main :=
  OMA.MO456495Proof.main_proof
