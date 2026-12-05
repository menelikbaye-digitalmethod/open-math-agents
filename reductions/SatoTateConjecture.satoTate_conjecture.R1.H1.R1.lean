import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R1
import Mathlib

/-! Reduction of angular Sato–Tate equidistribution to the symmetric-power character averages. -/

-- Credit: @samuelkahessay
namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1

open Real Filter SatoTateConjecture MeasureTheory Polynomial Polynomial.Chebyshev
open scoped Classical BigOperators Topology

/-- Hasse's bound outside the finitely many exceptional primes of the model. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∀ᶠ p : ℕ in atTop, p.Prime → |normalisedAp E p| ≤ 1

/-- Vanishing of every nonconstant symmetric-power character average. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N,
        (U ℝ (m : ℤ)).eval (normalisedAp E p)) / ((Nat.primesBelow N).card : ℝ))
        atTop (𝓝 0)

lemma cosine_integral (m : ℕ) (hm : 0 < m) :
    ∫ t in 0..π, cos ((m : ℝ) * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left cos (by positivity : (m : ℝ) ≠ 0),
    integral_cos]
  simp

lemma character_integral (m : ℕ) (hm : 0 < m) :
    ∫ t in 0..π, (U ℝ m).eval (cos t) * sin t ^ 2 = 0 := by
  have h (t : ℝ) : (U ℝ m).eval (cos t) * sin t ^ 2 =
      (cos ((m : ℝ) * t) - cos (((m + 2 : ℕ) : ℝ) * t)) / 2 := by
    rw [pow_two, ← mul_assoc, U_real_cos]
    push_cast
    rw [show (m : ℝ) * t = ((m : ℝ) + 1) * t - t by ring,
      show ((m : ℝ) + 2) * t = ((m : ℝ) + 1) * t + t by ring, cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
    cosine_integral m hm, cosine_integral (m + 2) (by omega)]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma weight_mass : 2 / π * (∫ t in 0..π, sin t ^ 2) = 1 := by
  rw [integral_sin_sq]
  simp [pi_ne_zero]

lemma eventually_primes_nonempty : ∀ᶠ N : ℕ in atTop, (Nat.primesBelow N).Nonempty := by
  filter_upwards [eventually_ge_atTop 3] with N hN
  exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩⟩

lemma polynomial_test (z : ℕ → ℝ)
    (moments : ∀ m : ℕ, 0 < m → Tendsto (fun N : ℕ =>
      𝔼 p ∈ Nat.primesBelow N, (U ℝ m).eval (z p)) atTop (𝓝 0))
    (P : Polynomial ℝ) :
    Tendsto (fun N : ℕ => 𝔼 p ∈ Nat.primesBelow N, P.eval (z p)) atTop
      (𝓝 (2 / π * ∫ t in 0..π, P.eval (cos t) * sin t ^ 2)) := by
  let S : Polynomial.Sequence ℝ := ⟨fun m => U ℝ m, degree_U_natCast ℝ⟩
  have hspan := S.span (fun i => isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (S.ne_zero i)))
  have hP : P ∈ Submodule.span ℝ (Set.range S) := by rw [hspan]; trivial
  induction hP using Submodule.span_induction with
  | mem P h =>
    obtain ⟨m, rfl⟩ := h
    change Tendsto (fun N : ℕ => 𝔼 p ∈ Nat.primesBelow N, (U ℝ m).eval (z p)) _ _
    change Tendsto _ _ (𝓝 (2 / π * ∫ t in 0..π, (U ℝ m).eval (cos t) * sin t ^ 2))
    cases m with
    | zero =>
      simp only [Nat.cast_zero, U_zero, eval_one, one_mul, weight_mass]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_primes_nonempty] with N hN
      exact (Finset.expect_const hN (1 : ℝ)).symm
    | succ n =>
      rw [character_integral _ (by omega), mul_zero]
      exact moments _ (by omega)
  | zero => simp
  | add P Q _ _ ihP ihQ =>
    simp only [eval_add, add_mul, Finset.expect_add_distrib]
    rw [intervalIntegral.integral_add, mul_add]
    · exact ihP.add ihQ
    all_goals apply Continuous.intervalIntegrable; fun_prop
  | smul c P _ ih =>
    simp only [eval_smul, smul_eq_mul, mul_assoc, ← Finset.mul_expect,
      intervalIntegral.integral_const_mul]
    rw [mul_left_comm]
    exact ih.const_mul c


/-- A larger compact interval can include every exceptional prime at once. -/
lemma bounded_samples (z : ℕ → ℝ)
    (hz : ∀ᶠ p : ℕ in atTop, p.Prime → |z p| ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p : ℕ, p.Prime → z p ∈ Set.Icc (-B) B := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hz
  let B := 1 + ∑ i ∈ Finset.range k, |z i|
  have hB : 1 ≤ B := by dsimp [B]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine ⟨B, hB, fun p hp => abs_le.mp ?_⟩
  by_cases h : k ≤ p
  · exact (hk p h hp).trans hB
  · have hb := Finset.single_le_sum (s := Finset.range k) (f := fun i => |z i|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge h))
    dsimp [B]
    linarith

lemma mass_error {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (hδ : ∀ t, |f (cos t) - g (cos t)| ≤ δ) :
    |(2 / π * ∫ t in 0..π, f (cos t) * sin t ^ 2) -
      (2 / π * ∫ t in 0..π, g (cos t) * sin t ^ 2)| ≤ 2 * δ := by
  have h (t : ℝ) : ‖f (cos t) * sin t ^ 2 - g (cos t) * sin t ^ 2‖ ≤ δ := by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (sin t))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one _)).trans (hδ t)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := π) (fun t _ => h t)
  rw [← mul_sub, ← intervalIntegral.integral_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / π)]
  · simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg pi_nonneg] at hI
    calc
      _ ≤ 2 / π * (δ * π) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by field_simp
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma continuous_test (z : ℕ → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hb : ∀ p : ℕ, p.Prime → z p ∈ Set.Icc (-B) B)
    (hpoly : ∀ P : Polynomial ℝ,
      Tendsto (fun N : ℕ => 𝔼 p ∈ Nat.primesBelow N, P.eval (z p)) atTop
        (𝓝 (2 / π * ∫ t in 0..π, P.eval (cos t) * sin t ^ 2)))
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => 𝔼 p ∈ Nat.primesBelow N, f (z p)) atTop
      (𝓝 (2 / π * ∫ t in 0..π, f (cos t) * sin t ^ 2)) := by
  let A (g : ℝ → ℝ) (N : ℕ) := 𝔼 p ∈ Nat.primesBelow N, g (z p)
  let I (g : ℝ → ℝ) := 2 / π * ∫ t in 0..π, g (cos t) * sin t ^ 2
  change Tendsto (A f) atTop (𝓝 (I f))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-B) B f hf.continuousOn δ hδ
  have hi : |I P.eval - I f| ≤ 2 * δ := mass_error P.continuous hf (fun t =>
    (hP _ ⟨(neg_le_neg hB).trans (neg_one_le_cos t), (cos_le_one t).trans hB⟩).le)
  have hp := Metric.tendsto_nhds.mp (hpoly P) δ hδ
  change ∀ᶠ N in atTop, dist (A P.eval N) (I P.eval) < δ at hp
  filter_upwards [hp, eventually_primes_nonempty] with N hn hN
  have hb' (p) (hm : p ∈ Nat.primesBelow N) := (abs_le.mp
    (hP _ (hb p (Nat.prime_of_mem_primesBelow hm))).le)
  have ha : |A P.eval N - A f N| ≤ δ := by
    dsimp [A]
    rw [← Finset.expect_sub_distrib, abs_le]
    exact ⟨Finset.le_expect hN (fun p hm => (hb' p hm).1),
      Finset.expect_le hN (fun p hm => (hb' p hm).2)⟩
  rw [Real.dist_eq] at hn ⊢
  have h₁ := abs_le.mp ha
  have h₂ := abs_lt.mp hn
  have h₃ := abs_le.mp hi
  apply abs_lt.mpr
  dsimp [δ] at *
  constructor <;> linarith


/-- Both ramps converge to the same integral, since their endpoint values have zero mass. -/
lemma ramp_integral (u v c : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π) :
    let d := fun x => min (x - cos v) (cos u - x)
    let R := fun (n : ℕ) (x : ℝ) => max 0 (min 1 ((n : ℝ) * d x + c))
    Tendsto (fun n => 2 / π * ∫ t in 0..π, R n (cos t) * sin t ^ 2) atTop
      (𝓝 (2 / π * ∫ t in u..v, sin t ^ 2)) := by
  intro d R
  apply Tendsto.const_mul
  simp only [intervalIntegral.integral_of_le pi_nonneg, intervalIntegral.integral_of_le huv]
  let μ := volume.restrict (Set.Ioc (0 : ℝ) π)
  let F := fun (n : ℕ) t => R n (cos t) * sin t ^ 2
  let g := (Set.Ioc u v).indicator (fun t => sin t ^ 2)
  have hg : (∫ t, g t ∂μ) = ∫ t in Set.Ioc u v, sin t ^ 2 := by
    dsimp [μ, g]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hu hv)]
  rw [← hg]
  change Tendsto (fun n => ∫ t, F n t ∂μ) atTop _
  apply tendsto_integral_filter_of_norm_le_const
  · apply Eventually.of_forall
    intro n
    apply Continuous.aestronglyMeasurable
    dsimp [F, R, d]
    fun_prop
  · refine ⟨1, Eventually.of_forall (fun n => Eventually.of_forall (fun t => ?_))⟩
    have hR : 0 ≤ R n (cos t) := le_max_left _ _
    have hR' : R n (cos t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    change ‖R n (cos t) * sin t ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg hR (sq_nonneg _))]
    exact (mul_le_of_le_one_right hR (sin_sq_le_one t)).trans hR'
  · change ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) π), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne u, volume.ae_ne v] with t htu htv ht
    by_cases hin : t ∈ Set.Ioc u v
    · have hd : 0 < d (cos t) := lt_min
          (sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi ht.1.le hv (lt_of_le_of_ne hin.2 htv)))
          (sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hu ht.2 hin.1))
      have hlarge := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd).eventually_ge_atTop
        (1 - c)
      apply tendsto_const_nhds.congr'
      filter_upwards [hlarge] with n hn
      change g t = R n (cos t) * sin t ^ 2
      simp [g, Set.indicator_of_mem hin, R, min_eq_left (by linarith : 1 ≤ (n : ℝ) * d (cos t) + c)]
    · have hd : d (cos t) < 0 := by
        by_cases hleft : t < u
        · exact (min_le_right _ _).trans_lt (sub_neg.mpr
            (cos_lt_cos_of_nonneg_of_le_pi ht.1.le (huv.trans hv) hleft))
        · have hright : v < t := lt_of_not_ge (fun h => hin ⟨lt_of_le_of_ne (le_of_not_gt hleft) htu.symm, h⟩)
          exact (min_le_left _ _).trans_lt (sub_neg.mpr
            (cos_lt_cos_of_nonneg_of_le_pi (hu.trans huv) ht.2 hright))
      have hsmall := ((tendsto_mul_const_atBot_of_neg hd).mpr
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_atBot (-c)
      apply tendsto_const_nhds.congr'
      filter_upwards [hsmall] with n hn
      change g t = R n (cos t) * sin t ^ 2
      have hzero : min 1 ((n : ℝ) * d (cos t) + c) ≤ 0 := (min_le_right _ _).trans (by linarith)
      simp [g, Set.indicator_of_notMem hin, R, max_eq_left hzero]

lemma angle_mem (u v x : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π) :
    (∃ t ∈ Set.Icc u v, x = cos t) ↔ cos v ≤ x ∧ x ≤ cos u := by
  constructor
  · rintro ⟨t, ⟨hut, htv⟩, rfl⟩
    exact ⟨cos_le_cos_of_nonneg_of_le_pi (hu.trans hut) hv htv,
      cos_le_cos_of_nonneg_of_le_pi hu (htv.trans hv) hut⟩
  · rintro ⟨hl, hr⟩
    refine ⟨arccos x, ⟨?_, ?_⟩, (cos_arccos ((neg_one_le_cos v).trans hl)
      (hr.trans (cos_le_one u))).symm⟩
    · simpa [arccos_cos hu (huv.trans hv)] using arccos_le_arccos hr
    · simpa [arccos_cos (hu.trans huv) hv] using arccos_le_arccos hl


theorem main : H1 → H2 → OMA.R_SatoTateConjecture_satoTate_conjecture_R1.H1 := by
  intro hasse moments E _ hCM u v hu huv hv
  let z := normalisedAp E
  let A (f : ℝ → ℝ) (N : ℕ) := 𝔼 p ∈ Nat.primesBelow N, f (z p)
  let I (f : ℝ → ℝ) := 2 / π * ∫ t in 0..π, f (cos t) * sin t ^ 2
  let L := 2 / π * ∫ t in u..v, sin t ^ 2
  obtain ⟨B, hB, hb⟩ := bounded_samples z (hasse E)
  have htests (f : ℝ → ℝ) (hf : Continuous f) : Tendsto (A f) atTop (𝓝 (I f)) := by
    apply continuous_test z B hB hb _ f hf
    apply polynomial_test z
    intro m hm
    simpa only [Finset.expect_eq_sum_div_card] using moments E hCM m hm
  let d := fun x => min (x - cos v) (cos u - x)
  let R (c : ℝ) (n : ℕ) (x : ℝ) := max 0 (min 1 ((n : ℝ) * d x + c))
  let χ (x : ℝ) : ℝ := if cos v ≤ x ∧ x ≤ cos u then 1 else 0
  have hR (c : ℝ) (n : ℕ) : Continuous (R c n) := by dsimp [R, d]; fun_prop
  have hlim (c : ℝ) : Tendsto (fun n => I (R c n)) atTop (𝓝 L) :=
    ramp_integral u v c hu huv hv
  have hs (n : ℕ) (x : ℝ) : R 0 n x ≤ χ x ∧ χ x ≤ R 1 n x := by
    by_cases hx : cos v ≤ x ∧ x ≤ cos u
    · have hd : 0 ≤ d x := le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
      have hn : 0 ≤ (n : ℝ) * d x := mul_nonneg (by positivity) hd
      simp [χ, hx, R, min_eq_left (by linarith : 1 ≤ (n : ℝ) * d x + 1)]
    · have hd : d x ≤ 0 := by
        by_cases hl : cos v ≤ x
        · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_lt (lt_of_not_ge (fun hr => hx ⟨hl, hr⟩))))
        · exact (min_le_left _ _).trans (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hl)))
      have hn : (n : ℝ) * d x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
      simp [χ, hx, R, max_eq_left ((min_le_right 1 _).trans hn)]
  have hcount : Tendsto (A χ) atTop (𝓝 L) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨n, hn⟩ := ((tendsto_order.mp (hlim 0)).1 a ha).exists
      filter_upwards [(tendsto_order.mp (htests _ (hR 0 n))).1 a hn] with N hN
      exact hN.trans_le (Finset.expect_le_expect fun p _ => (hs n (z p)).1)
    · intro b hb'
      obtain ⟨n, hn⟩ := ((tendsto_order.mp (hlim 1)).2 b hb').exists
      filter_upwards [(tendsto_order.mp (htests _ (hR 1 n))).2 b hn] with N hN
      exact lt_of_le_of_lt (Finset.expect_le_expect fun p _ => (hs n (z p)).2) hN
  apply hcount.congr
  intro N
  change (𝔼 p ∈ Nat.primesBelow N, χ (z p)) = _
  simp only [Finset.expect_eq_sum_div_card, χ, ← angle_mem u v _ hu huv hv, z,
    Finset.sum_boole]

end OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1
