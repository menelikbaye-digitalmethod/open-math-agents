import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1
-- Credit: @ancientastronauttheorist
--
-- Hecke's route (Hecke 1936) to the Hasse-Weil continuation: no modular form appears, only ONE
-- functional equation of the theta-like series of E on the positive real axis.
-- Notation: a_n are the coefficients of L(E, s) and F(t) = sum_n a_n exp(-2 pi n t) for t > 0
-- (this is f(i t) for the q-series f of E).
-- H1: absolute convergence of the Dirichlet series of E on Re s > 3/2 (Hasse bound). Word for
--     word the step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1, proved in this repository.
-- H2: Fricke functional equation. There are N >= 1 and a constant eps with
--         F(1 / (N t)) = eps * N t^2 * F(t)        for all t > 0.
--     PUBLISHED THEOREM: by modularity (Wiles 1995, Taylor-Wiles 1995,
--     Breuil-Conrad-Diamond-Taylor 2001) f is a newform of weight 2 and level N = conductor of E,
--     and a newform is an eigenvector of the Fricke involution W_N (Atkin-Lehner 1970, Theorem 3):
--     f(-1/(N tau)) = eps N tau^2 f(tau) up to the sign convention, read on tau = i t. The constant
--     eps is the root number of E (it is 1 or -1; main does not need that). H2 is much weaker
--     than modularity: it is a single identity on a half-line, it does not mention Gamma0(N),
--     and it is the hypothesis of Hecke's theorem rather than of the Eichler-Shimura dictionary.
-- What main proves (Mathlib only), i.e. Hecke's theorem for this series:
--   1. F is continuous on t > 0 and O(exp(-pi t)) at infinity (from H1);
--   2. H2 turns the exponential decay at infinity into decay faster than any power at 0+
--      (isBigO_zero_of_fricke): F(t) = eps / (N t^2) * F(1 / (N t));
--   3. hence the Mellin transform of F is entire, and it equals (2 pi)^(-s) Gamma(s) L(E, s) on
--      Re s > 3/2 by termwise Gamma integrals;
--   4. 1 / Gamma is entire, so L(s) = (2 pi)^s Gamma(s)^(-1) Mellin(F)(s) is an ENTIRE continuation
--      of L(E, s) (exists_entire_continuation);
--   5. a_1 = 1 (the L-function is multiplicative), so the series is not identically zero, the
--      continuation is not identically zero, and its order at s = 1 is a natural number.
-- Difference with the reductions R1 and R2 of the same step: those ask for a cusp form on
-- Gamma0(N) with the coefficients of E and use that its Hecke L-function is entire (Mathlib).
-- Here the entire continuation is constructed in the file from the functional equation.
-- The Mellin lemmas (mellin_entire, mellin_qser_eq, coeff_bound, qser_continuousOn,
-- qser_isBigO_atTop) are taken from the merged reduction
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2 of @tugayabdulla; the lemmas
-- LFunction_one and exists_LSeries_ne_zero follow the reduction R1 of this step by @rorcores.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3

open Complex MeasureTheory Filter Asymptotics Set Topology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, (E.LFunction n : ℂ) *
          ((Real.exp (-(2 * Real.pi * n * (1 / ((N : ℝ) * t)))) : ℝ) : ℂ)) =
        ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) *
          ∑' n : ℕ, (E.LFunction n : ℂ) * ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)

-- ### A. The first coefficient

/-- The local power series of a Weierstrass curve has constant coefficient `1`. -/
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local Euler factor of a Weierstrass curve is a multiplicative arithmetic function,
whether or not the residue field is finite. -/
theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The first coefficient of the L-function of a Weierstrass curve is `1`. -/
theorem LFunction_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have h : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _
      fun p ↦ isMultiplicative_localEulerFactor _ _
  exact h.map_one

/-- If the Dirichlet series of `W` converges absolutely on `Re s > 3/2`, it is not identically
zero there. -/
theorem exists_LSeries_ne_zero {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s) :
    ∃ s : ℂ, 3 / 2 < s.re ∧ LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) s ≠ 0 := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (W.LFunction n : ℂ)) ≤
      ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hne : ¬ ((fun x : ℝ ↦ LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) x) =ᶠ[Filter.atTop] 0) := by
    rw [LSeries_eventually_eq_zero_iff']
    rintro (h0 | htop)
    · have := h0 1 one_ne_zero
      simp [LFunction_one] at this
    · rw [htop] at habs
      exact absurd habs (by simp)
  have hfreq : ∃ᶠ x : ℝ in Filter.atTop,
      LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) x ≠ 0 := by
    rw [Filter.EventuallyEq] at hne
    exact Filter.not_eventually.mp hne
  obtain ⟨x, hx0, hx⟩ := (hfreq.and_eventually (Filter.eventually_gt_atTop (3 / 2 : ℝ))).exists
  exact ⟨(x : ℂ), by simpa using hx, hx0⟩

-- ### B. Mellin transforms of q-series

lemma mellin_entire (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0))
    (htop : f =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t))
    (hbot : ∀ N : ℕ, f =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ)) :
    Differentiable ℂ (mellin f) := by
  have hli : LocallyIntegrableOn f (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  intro s
  obtain ⟨N, hN⟩ := exists_nat_gt (-s.re)
  have hb : f =O[𝓝[>] 0] (· ^ (-(-(N : ℝ)))) := by
    simpa only [neg_neg] using hbot N
  exact mellin_differentiableAt_of_isBigO_rpow_exp Real.pi_pos hli htop hb (by linarith)

private lemma norm_exp_two_pi_I_D (n : ℕ) (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma coeff_bound_D (a : ℕ → ℂ) (ha0 : a 0 = 0) (h2 : LSeriesSummable a 2) (n : ℕ) :
    ‖a n‖ ≤ (∑' k, ‖LSeries.term a 2 k‖) * (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  have hle : ‖LSeries.term a 2 n‖ ≤ ∑' k, ‖LSeries.term a 2 k‖ :=
    h2.norm.le_tsum n (fun _ _ => norm_nonneg _)
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have heq : ‖LSeries.term a 2 n‖ = ‖a n‖ / (n : ℝ) ^ 2 := by
    rw [LSeries.norm_term_eq, if_neg hn]
    norm_num
  rw [heq, div_le_iff₀ hpos] at hle
  exact hle

lemma mellin_qser_eq (a : ℕ → ℂ) (r : ℝ) (ha0 : a 0 = 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) s =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s := by
  set b : ℕ → ℂ := fun n => a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))
    with hb
  have hb0 : b 0 = 0 := by simp [hb, ha0]
  have hnb : ∀ n, ‖b n‖ = ‖a n‖ := fun n => by
    rw [hb]; dsimp only; rw [norm_mul, norm_exp_two_pi_I_D, mul_one]
  have hs0 : 0 < s.re := by linarith
  set p : ℕ → ℝ := fun n => 2 * Real.pi * n with hp
  have hpp : ∀ n, b n = 0 ∨ 0 < p n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl hb0
    · right; simp only [hp]; have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
  have h2 : LSeriesSummable a 2 := hsum 2 (by norm_num)
  set C := ∑' k, ‖LSeries.term a 2 k‖
  have hterm : ∀ (t : ℝ) (n : ℕ), a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * t)) =
      b n * ((Real.exp (-p n * t) : ℝ) : ℂ) := by
    intro t n
    rw [hb, hp]; dsimp only
    rw [Complex.ofReal_exp, mul_assoc (a n), ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hF : ∀ t ∈ Ioi (0:ℝ), HasSum (fun n => b n * ((Real.exp (-p n * t) : ℝ) : ℂ))
      (∑' n : ℕ, a n *
        Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * t))) := by
    intro t ht
    simp_rw [hterm t]
    apply Summable.hasSum
    have ht' : 0 < 2 * Real.pi * t := by
      have := Real.pi_pos; have : (0:ℝ) < t := ht; positivity
    refine Summable.of_norm_bounded
      ((Real.summable_pow_mul_exp_neg_nat_mul 2 ht').mul_left C) (fun n => ?_)
    rw [norm_mul, hnb, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have : Real.exp (-p n * t) = Real.exp (-(2 * Real.pi * t) * n) := by
      rw [hp]; congr 1; ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_bound_D a ha0 h2 n) (Real.exp_pos _).le
  have h_sum : Summable fun n => ‖b n‖ / (p n) ^ s.re := by
    have hL := (hsum s hs).norm
    have := hL.mul_left (((2 * Real.pi) ^ s.re)⁻¹)
    refine this.congr (fun n => ?_)
    rw [LSeries.norm_term_eq, hnb]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    rw [if_neg hn, hp]; dsimp only
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
    field_simp
  have H := hasSum_mellin hpp hs0 hF h_sum
  rw [← H.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb0]
  rw [LSeries.term_of_ne_zero hn, hp]
  dsimp only
  have hpi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi (Nat.cast_nonneg _),
    Complex.cpow_neg]
  push_cast
  have h1 : ((2:ℂ) * Real.pi) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  have h2 : (n : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hn]
  field_simp

lemma coeff_bound (a : ℕ → ℂ) (h : LSeriesSummable a 2) (ha0 : a 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2 := by
  obtain ⟨B, hB⟩ := (h.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
  refine ⟨max B 0, le_max_right _ _, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  have h1 : ‖LSeries.term a 2 n‖ ≤ B := hB ⟨n, rfl⟩
  rw [LSeries.norm_term_eq, if_neg hn] at h1
  have hpos : (0 : ℝ) < (n : ℝ) ^ ((2 : ℂ).re) := by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  have h2 : (n : ℝ) ^ ((2 : ℂ).re) = (n : ℝ) ^ 2 := by
    norm_num
  rw [div_le_iff₀ hpos, h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma norm_qterm (a : ℕ → ℂ) (r y : ℝ) (n : ℕ) :
    ‖a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))‖ =
      ‖a n‖ * Real.exp (-(2 * Real.pi * n * y)) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [mul_add, Complex.mul_re, Complex.mul_im]

private lemma qterm_bound (a : ℕ → ℂ) (r C δ y : ℝ) (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2)
    (hy : δ ≤ y) (n : ℕ) :
    ‖a n * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))‖ ≤
      C * ((n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * δ) * n)) := by
  rw [norm_qterm, ← mul_assoc]
  apply mul_le_mul (hC n) _ (Real.exp_pos _).le ((norm_nonneg _).trans (hC n))
  apply Real.exp_le_exp.mpr
  have : (0 : ℝ) ≤ 2 * Real.pi * n := by positivity
  nlinarith

lemma qser_continuousOn (a : ℕ → ℂ) (r C : ℝ) (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    ContinuousOn (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) (Ioi 0) := by
  intro y0 hy0
  have hy0' : (0 : ℝ) < y0 := hy0
  have hδ : (0 : ℝ) < 2 * Real.pi * (y0 / 2) := by positivity
  have hcont : ContinuousOn (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y))) (Ioi (y0 / 2)) := by
    refine continuousOn_tsum (u := fun n : ℕ =>
      C * ((n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * (y0 / 2)) * n))) (fun n => ?_)
      ((Real.summable_pow_mul_exp_neg_nat_mul 2 hδ).mul_left C) (fun n y hy => ?_)
    · fun_prop
    · exact qterm_bound a r C (y0 / 2) y hC (le_of_lt hy) n
  have hmem : Ioi (y0 / 2) ∈ 𝓝 y0 := Ioi_mem_nhds (by linarith)
  exact (hcont.continuousAt hmem).continuousWithinAt

lemma qser_isBigO_atTop (a : ℕ → ℂ) (r C : ℝ) (ha0 : a 0 = 0)
    (hC : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2) :
    (fun y : ℝ => ∑' n : ℕ, a n *
      Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℂ) + Complex.I * y)))
      =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs : Summable fun n : ℕ => C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 2 hpi).mul_left C
  set K := ∑' n : ℕ, C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) with hK
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine tsum_of_norm_bounded (hs.hasSum.mul_right (Real.exp (-Real.pi * y))) (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  rw [norm_qterm]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc ‖a n‖ * Real.exp (-(2 * Real.pi * n * y))
      ≤ (C * (n : ℝ) ^ 2) * Real.exp (-Real.pi * n + -Real.pi * y) := by
        apply mul_le_mul (hC n) _ (Real.exp_pos _).le ((norm_nonneg _).trans (hC n))
        apply Real.exp_le_exp.mpr
        have h1 : (n : ℝ) + y ≤ 2 * n * y := by nlinarith
        nlinarith
    _ = C * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * n)) * Real.exp (-Real.pi * y) := by
        rw [Real.exp_add]; ring

-- ### C. Hecke's argument

/-- **Decay at zero from the Fricke functional equation.** If `F(1/(N t)) = ε N t² F(t)` for
`t > 0` and `F` decays exponentially at infinity, then `F` decays faster than any power at `0+`. -/
theorem isBigO_zero_of_fricke (F : ℝ → ℂ) (N : ℝ) (hN : 0 < N) (ε : ℂ)
    (hfe : ∀ t : ℝ, 0 < t → F (1 / (N * t)) = ε * ((N * t ^ 2 : ℝ) : ℂ) * F t)
    (htop : F =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t)) (M : ℕ) :
    F =O[𝓝[>] 0] fun t : ℝ => t ^ (M : ℝ) := by
  have h1 : F =O[atTop] fun u : ℝ => u ^ (-((M + 2 : ℕ) : ℝ)) :=
    htop.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos _).isBigO
  obtain ⟨c, hc, hb⟩ := h1.exists_pos
  have hk : Tendsto (fun t : ℝ => 1 / (N * t)) (𝓝[>] 0) atTop := by
    have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (inv_pos.mpr hN)
    refine h.congr fun t => ?_
    rw [one_div, mul_inv]
  have hev := hk.eventually (hb.bound.and (eventually_gt_atTop 0))
  refine IsBigO.of_bound (‖ε‖ * N * c * N ^ M) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  obtain ⟨hbt, hu0⟩ := ht
  have ht0' : (0 : ℝ) < t := ht0
  have hF : F t = ε * ((N * (1 / (N * t)) ^ 2 : ℝ) : ℂ) * F (1 / (N * t)) := by
    have h := hfe (1 / (N * t)) hu0
    have e : 1 / (N * (1 / (N * t))) = t := by field_simp
    rw [e] at h
    exact h
  have hnu : ‖(1 / (N * t)) ^ (-((M + 2 : ℕ) : ℝ))‖ = ((1 / (N * t)) ^ (M + 2))⁻¹ := by
    rw [Real.rpow_neg hu0.le, Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnt : ‖t ^ (M : ℝ)‖ = t ^ M := by
    rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnu] at hbt
  rw [hnt, hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  calc ‖ε‖ * (N * (1 / (N * t)) ^ 2) * ‖F (1 / (N * t))‖
      ≤ ‖ε‖ * (N * (1 / (N * t)) ^ 2) * (c * ((1 / (N * t)) ^ (M + 2))⁻¹) := by
        apply mul_le_mul_of_nonneg_left hbt
        positivity
    _ = ‖ε‖ * N * c * ((1 / (N * t)) ^ 2 * ((1 / (N * t)) ^ (M + 2))⁻¹) := by ring
    _ = ‖ε‖ * N * c * N ^ M * t ^ M := by
        have hNt : (N * t) ^ 2 ≠ 0 := by positivity
        have key : (1 / (N * t)) ^ 2 * ((1 / (N * t)) ^ (M + 2))⁻¹ = N ^ M * t ^ M := by
          rw [one_div, inv_pow, inv_pow, inv_inv, pow_add, ← mul_pow N t M, ← mul_assoc,
            mul_comm _ ((N * t) ^ M), mul_assoc, inv_mul_cancel₀ hNt, mul_one]
        rw [key]
        ring

/-- **Hecke's theorem** for a Dirichlet series with one Fricke functional equation: if the series
converges absolutely on `Re s > 3/2` and `F(t) = ∑ a_n exp(-2π n t)` satisfies
`F(1/(N t)) = ε N t² F(t)`, then the Dirichlet series has an entire continuation. -/
theorem exists_entire_continuation (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) (N : ℝ) (hN : 0 < N) (ε : ℂ)
    (hfe : ∀ t : ℝ, 0 < t →
      (∑' n : ℕ, a n * ((Real.exp (-(2 * Real.pi * n * (1 / (N * t)))) : ℝ) : ℂ)) =
        ε * ((N * t ^ 2 : ℝ) : ℂ) *
          ∑' n : ℕ, a n * ((Real.exp (-(2 * Real.pi * n * t)) : ℝ) : ℂ)) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries a s := by
  obtain ⟨C, -, hC⟩ := coeff_bound a (hsum 2 (by norm_num)) ha0
  set F : ℝ → ℂ := fun y : ℝ => ∑' n : ℕ, a n *
    Complex.exp (2 * Real.pi * Complex.I * n * (((0 : ℝ) : ℂ) + Complex.I * y)) with hFdef
  have hFreal : ∀ y : ℝ, F y = ∑' n : ℕ, a n * ((Real.exp (-(2 * Real.pi * n * y)) : ℝ) : ℂ) := by
    intro y
    rw [hFdef]
    dsimp only
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]
    congr 2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcont : ContinuousOn F (Ioi 0) := qser_continuousOn a 0 C hC
  have htop : F =O[atTop] fun t : ℝ => Real.exp (-Real.pi * t) :=
    qser_isBigO_atTop a 0 C ha0 hC
  have hfe' : ∀ t : ℝ, 0 < t → F (1 / (N * t)) = ε * ((N * t ^ 2 : ℝ) : ℂ) * F t := by
    intro t ht
    rw [hFreal, hFreal]
    exact hfe t ht
  have hdiff : Differentiable ℂ (mellin F) :=
    mellin_entire F hcont htop (isBigO_zero_of_fricke F N hN ε hfe' htop)
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  refine ⟨fun s => ((2 * Real.pi : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹ * mellin F s, ?_, ?_⟩
  · exact ((differentiable_id.const_cpow (Or.inl h2pi)).mul
      Complex.differentiable_one_div_Gamma).mul hdiff
  · intro s hs
    have hm := mellin_qser_eq a 0 ha0 hsum s hs
    have hL : (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * n * ((0 : ℝ) : ℂ))) = a := by
      funext n
      simp
    rw [hL] at hm
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hp : ((2 * Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => h2pi h.1
    show ((2 * Real.pi : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹ * mellin F s = LSeries a s
    rw [hm, Complex.cpow_neg]
    field_simp

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H1 := by
  intro h1 h2 E hE
  obtain ⟨N, ε, hN, hfe⟩ := h2 E
  obtain ⟨L, hdiff, hLs⟩ := exists_entire_continuation (fun n : ℕ ↦ (E.LFunction n : ℂ))
    (by simp) (h1 E) (N : ℝ) (by exact_mod_cast hN) ε hfe
  obtain ⟨s, hs, hne⟩ := exists_LSeries_ne_zero E (h1 E)
  have han : AnalyticAt ℂ L 1 := hdiff.analyticAt 1
  have hfin : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hzero : Set.EqOn L 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun z _ ↦ hdiff.analyticAt z) isPreconnected_univ (Set.mem_univ 1)
        (analyticOrderAt_eq_top.mp htop)
    exact hne ((hLs s hs).symm.trans (hzero (Set.mem_univ s)))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨L, n, ⟨fun z ↦ (hdiff.analyticAt z).meromorphicAt, hLs⟩, ?_⟩
  rw [han.meromorphicOrderAt_eq, ← hn]
  rfl

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3
