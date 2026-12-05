import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! A real-variable continuation criterion: Mellin-transform weighted exponential sums
on successively larger half-planes and glue by the identity theorem. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2
-- Credit: @theopavlove

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2

lemma polynomial_exp_bound {q δ t : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) (ht : δ ≤ t) (p : ℕ) :
    q ^ p * Real.exp (-q * t) ≤ ((p.factorial : ℝ) / (δ / 2) ^ p) * Real.exp (-t / 2) := by
  have hq0 : 0 ≤ q := by linarith
  have hf : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hp : 0 < (δ / 2) ^ p := pow_pos (by positivity) _
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (q * (δ / 2)) (mul_nonneg hq0 (by positivity : 0 ≤ δ / 2)) p)
  rw [mul_pow] at h
  have h' : q ^ p ≤ ((p.factorial : ℝ) / (δ / 2) ^ p) * Real.exp (q * (δ / 2)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm (p.factorial : ℝ)]
    exact h
  have he : q * (δ / 2) + -q * t ≤ -t / 2 := by
    have h₁ := mul_le_mul_of_nonneg_left ht hq0
    have ht0 : 0 ≤ t := hδ.le.trans ht
    have h₂ := mul_le_mul_of_nonneg_right hq ht0
    nlinarith
  calc
    _ ≤ (((p.factorial : ℝ) / (δ / 2) ^ p) * Real.exp (q * (δ / 2))) * Real.exp (-q * t) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = ((p.factorial : ℝ) / (δ / 2) ^ p) * Real.exp (q * (δ / 2) + -q * t) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

lemma weighted_term_bound {a : ℕ → ℂ} (ha : a 0 = 0) (k m n : ℕ) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    ‖a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ)‖ ≤
      (((m + k).factorial : ℝ) / (δ / 2) ^ (m + k) * (‖a n‖ / (n : ℝ) ^ k)) * Real.exp (-t / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha]
  have hnk : 0 < (n : ℝ) ^ k := pow_pos (by exact_mod_cast hn) _
  have h := polynomial_exp_bound (show 1 ≤ (n : ℝ) by exact_mod_cast hn) hδ ht (m + k)
  rw [norm_mul, norm_mul, norm_pow, norm_natCast, norm_real, Real.norm_eq_abs, Real.abs_exp]
  calc
    _ = (‖a n‖ / (n : ℝ) ^ k) * ((n : ℝ) ^ (m + k) * Real.exp (-(n : ℝ) * t)) := by
      rw [pow_add]
      field_simp [hnk.ne']
    _ ≤ (‖a n‖ / (n : ℝ) ^ k) * ((((m + k).factorial : ℝ) / (δ / 2) ^ (m + k)) * Real.exp (-t / 2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma weighted_exp_series {a : ℕ → ℂ} (ha : a 0 = 0) {k : ℕ}
    (hA : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ k)) (m : ℕ) :
    let f := fun t : ℝ ↦ ∑' n : ℕ, a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ)
    (∀ t ∈ Ioi 0, HasSum (fun n : ℕ ↦ a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ)) (f t)) ∧
    LocallyIntegrableOn f (Ioi 0) ∧
    f =O[atTop] (fun t : ℝ ↦ Real.exp (-(1/2 : ℝ) * t)) := by
  intro f
  let B (δ : ℝ) (n : ℕ) := (((m + k).factorial : ℝ) / (δ / 2) ^ (m + k)) * (‖a n‖ / (n : ℝ) ^ k)
  have hsB (δ : ℝ) : Summable (B δ) := hA.mul_left _
  have hB (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : 0 ≤ B δ n := by dsimp [B]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (((hsB t).mul_right (Real.exp (-t / 2))).of_norm_bounded
      (fun n ↦ weighted_term_bound ha k m n ht le_rfl)).hasSum
  · apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    intro t ht
    have ht' : 0 < t / 2 := half_pos ht
    have hc : ContinuousOn f (Ioi (t / 2)) := by
      refine continuousOn_tsum (fun _ ↦ Continuous.continuousOn (by fun_prop)) (hsB (t / 2)) ?_
      intro n x hx
      refine (weighted_term_bound ha k m n ht' hx.le).trans ?_
      have hx' : 0 ≤ x := ht'.le.trans hx.le
      exact mul_le_of_le_one_right (hB _ ht' _) (Real.exp_le_one_iff.mpr (by linarith))
    exact (hc.continuousAt (Ioi_mem_nhds (half_lt_self ht))).continuousWithinAt
  · refine IsBigO.of_bound (∑' n, B 1 n) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hs := (hsB 1).mul_right (Real.exp (-t / 2))
    have hb (n : ℕ) := weighted_term_bound ha k m n one_pos ht
    have hn := hs.of_norm_bounded hb
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, show -(1 / 2 : ℝ) * t = -t / 2 by ring, ← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm hn.norm).trans (hn.norm.tsum_le_tsum hb hs)

lemma weighted_mellin_eq {a : ℕ → ℂ} (ha : a 0 = 0) {k : ℕ}
    (hA : LSeriesSummable a (k : ℂ)) (m : ℕ) {z : ℂ} (hz : (k : ℝ) < z.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun n : ℕ ↦ a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ))
      ((fun t : ℝ ↦ ∑' n : ℕ, a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ)) t)) :
    mellin (fun t : ℝ ↦ ∑' n : ℕ, a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ)) (z + m) =
      Gamma (z + m) * LSeries a z := by
  have hz' : 0 < (z + m).re := by
    simp only [add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  let b : ℕ → ℂ := fun n ↦ a n * (n : ℂ) ^ m
  have hb : b 0 = 0 := by simp [b, ha]
  have ht (n : ℕ) : LSeries.term b (z + m) n = LSeries.term a z n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', cpow_add _ _ (by exact_mod_cast hn.ne'), cpow_natCast]
    change a n * (n : ℂ) ^ m / ((n : ℂ) ^ z * (n : ℂ) ^ m) = _
    rw [mul_div_mul_right _ _ (pow_ne_zero _ (by exact_mod_cast hn.ne'))]
  have hs : Summable (fun n : ℕ ↦ ‖b n‖ / (n : ℝ) ^ (z + m).re) := by
    have h := (hA.of_re_le_re (by simpa using hz.le) : LSeriesSummable a z)
    rw [LSeriesSummable, ← summable_norm_iff] at h
    refine h.congr (fun n ↦ ?_)
    rw [← ht n, LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb]
    · simp [hn.ne']
  have hp (n : ℕ) : b n = 0 ∨ 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl hb
    · exact Or.inr (by exact_mod_cast hn)
  have h := hasSum_mellin (a := b) (p := fun n : ℕ ↦ (n : ℝ)) hp hz' hF hs
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  refine tsum_congr (fun n ↦ ?_)
  rw [← ht n, LSeries.term_of_ne_zero' (ne_of_apply_ne re hz'.ne'), mul_div_assoc]
  simp

/-- Mellin transforms of the weighted sums agree on overlapping half-planes. -/
lemma entire_of_weighted_exponentials {a : ℕ → ℂ} (ha : a 0 = 0) {k : ℕ}
    (hA : LSeriesSummable a (k : ℂ))
    (hZ : ∀ r : ℕ, ∃ m : ℕ, r ≤ m ∧
      (fun t : ℝ ↦ ∑' n : ℕ, a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ))
        =O[𝓝[>] 0] (fun t ↦ t ^ ((r : ℝ) - (m : ℝ)))) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z : ℂ, (k : ℝ) < z.re → L z = LSeries a z := by
  choose M _ hZ using hZ
  have hs : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ k) := by
    rw [LSeriesSummable, ← summable_norm_iff] at hA
    refine hA.congr (fun n ↦ ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha]
    · simp [hn.ne']
  let f (m : ℕ) (t : ℝ) := ∑' n : ℕ, a n * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ)
  let F (r : ℕ) (z : ℂ) := (Gamma (z + M r))⁻¹ * mellin (f (M r)) (z + M r)
  have hAna (r : ℕ) : AnalyticOnNhd ℂ (F r) {z | -(r : ℝ) < z.re} := by
    apply (Complex.analyticOnNhd_iff_differentiableOn (isOpen_lt continuous_const continuous_re)).mpr
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hm : (M r : ℝ) - (r : ℝ) < (z + M r).re := by
      change -(r : ℝ) < z.re at hz
      simp only [add_re, natCast_re]
      linarith
    have hbot : f (M r) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-((M r : ℝ) - (r : ℝ)))) := by
      simpa only [f, neg_sub] using hZ r
    have hmell : DifferentiableAt ℂ (mellin (f (M r))) (z + M r) :=
      mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1/2)
        (weighted_exp_series ha hs (M r)).2.1 (weighted_exp_series ha hs (M r)).2.2 hbot hm
    have hshift : DifferentiableAt ℂ (fun w : ℂ ↦ w + M r) z := by fun_prop
    have h₁ := differentiable_one_div_Gamma.differentiableAt.comp z hshift
    have h₂ := hmell.comp z hshift
    exact h₁.mul h₂
  have hRight (r : ℕ) (z : ℂ) (hz : (k : ℝ) < z.re) : F r z = LSeries a z := by
    change (Gamma (z + M r))⁻¹ * _ = _
    rw [weighted_mellin_eq ha hA (M r) hz (weighted_exp_series ha hs (M r)).1, ← mul_assoc,
      inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos (by
        simp only [add_re, natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (M r)])), one_mul]
  have hCompat (m n : ℕ) {z : ℂ} (hm : -(m : ℝ) < z.re) (hn : -(n : ℝ) < z.re) : F m z = F n z := by
    let c := max (-(m : ℝ)) (-(n : ℝ))
    let z₀ : ℂ := ((k : ℝ) + 1 : ℝ)
    have hsub₁ : {w : ℂ | c < w.re} ⊆ {w : ℂ | -(m : ℝ) < w.re} :=
      fun w hw ↦ (le_max_left (-(m : ℝ)) (-(n : ℝ))).trans_lt (show c < w.re from hw)
    have hsub₂ : {w : ℂ | c < w.re} ⊆ {w : ℂ | -(n : ℝ) < w.re} :=
      fun w hw ↦ (le_max_right (-(m : ℝ)) (-(n : ℝ))).trans_lt (show c < w.re from hw)
    have h₀ : (k : ℝ) < z₀.re := by simp [z₀]
    have hz₀ : z₀ ∈ {w : ℂ | c < w.re} := by
      change c < z₀.re
      refine lt_of_le_of_lt (max_le ?_ ?_) h₀ <;> linarith [Nat.cast_nonneg (α := ℝ) k,
        Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    have he : F m =ᶠ[𝓝 z₀] F n := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h₀] with w hw
      exact (hRight m w hw).trans (hRight n w hw).symm
    exact ((hAna m).mono hsub₁).eqOn_of_preconnected_of_eventuallyEq ((hAna n).mono hsub₂)
      (convex_halfSpace_re_gt c).isPreconnected hz₀ he (max_lt hm hn)
  let N (z : ℂ) : ℕ := ⌈-z.re⌉₊ + 1
  have hN (z : ℂ) : -(N z : ℝ) < z.re := by
    dsimp [N]
    push_cast
    linarith [Nat.le_ceil (-z.re)]
  let L (z : ℂ) := F (N z) z
  refine ⟨L, fun z ↦ ?_, fun z hz ↦ hRight (N z) z hz⟩
  apply AnalyticAt.differentiableAt
  apply (hAna (N z) z (hN z)).congr
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (hN z)] with w hw
  exact hCompat (N z) (N w) hw (hN w)

/-- Absolute convergence at some nonnegative integer. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ k : ℕ, LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) (k : ℂ)

/-- Arbitrarily large gains on the growth of a weighted exponential sum at zero.
For each desired leftward shift r, one weight m suffices. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∀ r : ℕ, ∃ m : ℕ, r ≤ m ∧
      (fun t : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ))
        =O[𝓝[>] 0] (fun t ↦ t ^ ((r : ℝ) - (m : ℝ)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨k, hk⟩ := h1 K E
  obtain ⟨L, hL, hR⟩ := entire_of_weighted_exponentials
    (a := fun n ↦ (E.LFunction n : ℂ)) (by simp) hk (h2 K E)
  refine ⟨L, fun z ↦ (hL.analyticAt z).meromorphicAt, (k : ℝ), fun x hx ↦ ?_⟩
  exact hR (x : ℂ) (by simpa using hx)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2
