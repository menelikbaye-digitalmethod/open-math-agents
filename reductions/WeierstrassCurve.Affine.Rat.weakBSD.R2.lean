import FormalConjectures.Millennium.BSD
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A reduction of weak Birch–Swinnerton-Dyer over the rationals using the
root number and the logarithmic Mellin moments of a weight-two modular form. -/


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

/-- Reflecting the completed L-function multiplies its n-th central derivative
by (-1)^n. An incompatible root number forces that derivative to vanish. -/
theorem central_derivative_zero_of_root_number_mismatch
    {Λ : ℂ → ℂ} {ε : ℂ} (hReflection : ∀ s, Λ (2 - s) = ε * Λ s)
    {n : ℕ} (hmismatch : (-1 : ℂ) ^ n ≠ ε) : iteratedDeriv n Λ 1 = 0 := by
  have hfun : (fun s : ℂ ↦ Λ (2 - s)) = fun s ↦ ε * Λ s := funext hReflection
  have hEq := congrArg (fun F : ℂ → ℂ ↦ iteratedDeriv n F 1) hfun
  simp only [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field, smul_eq_mul,
    show (2 - 1 : ℂ) = 1 by norm_num] at hEq
  exact (mul_eq_zero.mp (show ((-1 : ℂ) ^ n - ε) * iteratedDeriv n Λ 1 = 0 by
    rw [sub_mul, hEq, sub_self])).resolve_left (sub_ne_zero.mpr hmismatch)

/-- The functional equation fixes the parity of every nonzero central derivative. -/
theorem root_number_eq_sign_of_nonzero_central_derivative
    {Λ : ℂ → ℂ} {ε : ℂ} (hReflection : ∀ s, Λ (2 - s) = ε * Λ s)
    {n : ℕ} (hnonzero : iteratedDeriv n Λ 1 ≠ 0) : (-1 : ℂ) ^ n = ε := by
  by_contra h
  exact hnonzero (central_derivative_zero_of_root_number_mismatch hReflection h)

/-- When the root number has parity r, it suffices to rule out the compatible
central derivatives strictly below r and find a nonzero derivative at any
index at most r + 1. The functional equation eliminates r + 1. -/
theorem central_order_eq_iff_derivative_window {Λ : ℂ → ℂ} {r : ℕ}
    (hΛ : AnalyticAt ℂ Λ 1) (hReflection : ∀ s, Λ (2 - s) = (-1 : ℂ) ^ r * Λ s) :
    analyticOrderAt Λ 1 = r ↔
      (∀ n < r, (-1 : ℂ) ^ n = (-1 : ℂ) ^ r → iteratedDeriv n Λ 1 = 0) ∧
        ∃ n ≤ r + 1, iteratedDeriv n Λ 1 ≠ 0 := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hΛ]
  constructor
  · rintro ⟨hBelow, hr⟩
    exact ⟨fun n hn _ ↦ hBelow n hn, ⟨r, Nat.le_succ r, hr⟩⟩
  · rintro ⟨hLow, n, hn, hNZ⟩
    have hBelow : ∀ k < r, iteratedDeriv k Λ 1 = 0 := by
      intro k hk
      by_cases hp : (-1 : ℂ) ^ k = (-1 : ℂ) ^ r
      · exact hLow k hk hp
      · exact central_derivative_zero_of_root_number_mismatch hReflection hp
    have hp := root_number_eq_sign_of_nonzero_central_derivative hReflection hNZ
    have hNotNext : n ≠ r + 1 := by
      intro he
      rw [he, pow_succ, mul_neg_one] at hp
      have hPow : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      exact hPow (by linear_combination (-1 / 2 : ℂ) * hp)
    have hNotBelow : ¬ n < r := fun h ↦ hNZ (hBelow n h)
    have hEq : n = r := by omega
    exact ⟨hBelow, hEq ▸ hNZ⟩

/-- On the exact weak BSD statement used by the project, a nonvanishing
analytic completion factor preserves the order of the continuation at 1.
If the completed functional equation has the parity of the Mordell–Weil rank,
the indicated derivative window is equivalent to weak BSD for this curve. -/
theorem weakBSD_iff_central_derivative_window
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] {L C : ℂ → ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hC : AnalyticAt ℂ C 1) (hC1 : C 1 ≠ 0)
    (hReflection : ∀ s, (C * L) (2 - s) = (-1 : ℂ) ^ Module.finrank ℤ E.Point * (C * L) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      (∀ n < Module.finrank ℤ E.Point, (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
        iteratedDeriv n (C * L) 1 = 0) ∧
        ∃ n ≤ Module.finrank ℤ E.Point + 1, iteratedDeriv n (C * L) 1 ≠ 0 := by
  let r := Module.finrank ℤ E.Point
  have hLmer := hL.hasMeromorphicContinuation
  have hWeak : WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ meromorphicOrderAt L 1 = r := by
    refine ⟨?_, fun h ↦ ⟨L, hLmer, h⟩⟩
    rintro ⟨L', hL', hOrder⟩
    rwa [meromorphicOrderAt_congr (hLmer.unique hL' 1)]
  have hOrder : analyticOrderAt (C * L) 1 = analyticOrderAt L 1 := by
    rw [analyticOrderAt_mul hC (hL.1 1), hC.analyticOrderAt_eq_zero.mpr hC1, zero_add]
  rw [hWeak, (hL.1 1).meromorphicOrderAt_eq, ← hOrder]
  change (analyticOrderAt (C * L) 1).map (Nat.cast : ℕ → ℤ) = ((r : ℤ) : WithTop ℤ) ↔ _
  rw [← ENat.map_natCast (Nat.cast : ℕ → ℤ) r, ENat.map_natCast_inj]
  exact central_order_eq_iff_derivative_window (hC.mul (hL.1 1)) hReflection

open Asymptotics Filter MeasureTheory Set
open scoped Topology BigOperators

variable {P : WeakFEPair ℂ}

private theorem logPow_top (n : ℕ) :
    (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] fun t ↦ t ^ (1 : ℝ) := by
  simp only [Real.rpow_one]
  change (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] (id : ℝ → ℝ)
  exact (Real.isLittleO_pow_log_id_atTop (n := n)).isBigO

private theorem logPow_zero (n : ℕ) :
    (fun t : ℝ ↦ Real.log t ^ n) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ (-1 : ℝ) := by
  rw [← isBigO_norm_left]
  simpa only [Real.norm_eq_abs, abs_pow, Real.rpow_natCast] using
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ) (by norm_num : (-1 : ℝ) < 0)).isBigO

private theorem moment_top (hP : IsStrongFEPair P) (n : ℕ) (a : ℝ) :
    (fun t ↦ Real.log t ^ n • P.f t) =O[atTop] fun t ↦ t ^ a := by
  refine ((logPow_top n).smul (hP.hf_top (a - 1))).congr' (EventuallyEq.rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [smul_eq_mul, ← Real.rpow_add ht, show (1 : ℝ) + (a - 1) = a by ring]

private theorem moment_zero (hP : IsStrongFEPair P) (n : ℕ) (a : ℝ) :
    (fun t ↦ Real.log t ^ n • P.f t) =O[𝓝[>] (0 : ℝ)] fun t ↦ t ^ a := by
  refine ((logPow_zero n).smul (hP.hf_zero (a + 1))).congr' (EventuallyEq.rfl) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [smul_eq_mul, ← Real.rpow_add ht0, show (-1 : ℝ) + (a + 1) = a by ring]

private theorem moment_locally_integrable (P : WeakFEPair ℂ) (n : ℕ) :
    LocallyIntegrableOn (fun t ↦ Real.log t ^ n • P.f t) (Ioi 0) :=
  P.hf_int.continuousOn_smul isOpen_Ioi.isLocallyClosed
    ((Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).pow n)

private theorem moment_integrable (hP : IsStrongFEPair P) (n : ℕ) :
    IntegrableOn (fun t ↦ Real.log t ^ n • P.f t) (Ioi 0) := by
  have h := mellinConvergent_of_isBigO_rpow (s := (1 : ℂ)) (a := (2 : ℝ)) (b := 0)
    (moment_locally_integrable P n) (moment_top hP n (-2)) (by norm_num)
    (by simpa using moment_zero hP n 0) (by norm_num)
  simpa [MellinConvergent] using h

/-- All derivatives of the completed L-function of a strong functional-equation
pair are Mellin transforms with the corresponding power of log as weight. -/
theorem iteratedDeriv_completed_eq_mellin_logPow (hP : IsStrongFEPair P) (n : ℕ) :
    iteratedDeriv n P.Λ = fun s ↦ mellin (fun t ↦ Real.log t ^ n • P.f t) s := by
  induction n with
  | zero => simpa using hP.Λ_eq
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h := mellin_hasDerivAt_of_isBigO_rpow (s := s) (a := s.re + 1) (b := s.re - 1)
      (moment_locally_integrable P n) (moment_top hP n (-(s.re + 1))) (by linarith)
      (moment_zero hP n (-(s.re - 1))) (by linarith)
    simpa only [pow_succ', mul_smul] using h.2.deriv

/-- The n-th central derivative is the n-th logarithmic moment on (0,∞). -/
theorem central_derivative_eq_logMoment (hP : IsStrongFEPair P) (n : ℕ) :
    iteratedDeriv n P.Λ 1 = ∫ t in Ioi (0 : ℝ), Real.log t ^ n • P.f t := by
  rw [iteratedDeriv_completed_eq_mellin_logPow hP]
  simp [mellin]

/-- For a self-dual weight-two functional-equation pair, the central moment
on (0,∞) folds at t = 1. In compatible parity the tail integral is doubled. -/
theorem central_derivative_eq_tail_logMoment (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hSelf : P.g = P.f) (n : ℕ) :
    iteratedDeriv n P.Λ 1 = (1 + P.ε * (-1 : ℂ) ^ n) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t := by
  let F : ℝ → ℂ := fun t ↦ Real.log t ^ n • P.f t
  let J := Ioc (0 : ℝ) 1
  let tail := Ioi (1 : ℝ)
  have hInt : IntegrableOn F (Ioi 0) := moment_integrable hP n
  have hSplit : (∫ t in Ioi (0 : ℝ), F t) = (∫ t in J, F t) + ∫ t in tail, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2)
      measurableSet_Ioi (hInt.mono_set Ioc_subset_Ioi_self)
      (hInt.mono_set (Ioi_subset_Ioi (by norm_num)))
  have hRestrict : mellin (indicator J F) 1 = ∫ t in J, F t := by
    simp only [mellin, sub_self, Complex.cpow_zero, one_smul]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hLeft : (∫ t in J, F t) = (P.ε * (-1 : ℂ) ^ n) * ∫ t in tail, F t := by
    have hInvert :
        mellin (fun t : ℝ ↦ indicator J F t⁻¹) (-1 : ℂ) = mellin (indicator J F) 1 := by
      simpa only [neg_neg] using mellin_comp_inv (indicator J F) (-1 : ℂ)
    rw [← hRestrict, ← hInvert]
    change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((-1 : ℂ) - 1) • indicator J F t⁻¹) =
      (P.ε * (-1 : ℂ) ^ n) * ∫ t in tail, F t
    have hEq :
        (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((-1 : ℂ) - 1) • indicator J F t⁻¹) =
          ∫ t : ℝ in Ioi 0, indicator (Ici (1 : ℝ)) (fun u ↦
            (P.ε * (-1 : ℂ) ^ n) * F u) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change (t : ℂ) ^ ((-1 : ℂ) - 1) • indicator J F t⁻¹ = _
      have ht0 : 0 < t := ht
      have hInv : t⁻¹ ∈ J ↔ t ∈ Ici (1 : ℝ) := by
        change (0 < t⁻¹ ∧ t⁻¹ ≤ 1) ↔ 1 ≤ t
        rw [and_iff_right (inv_pos.mpr ht0), inv_le_one₀ ht0]
      by_cases h : t ∈ Ici (1 : ℝ)
      · rw [indicator_of_mem (hInv.mpr h), indicator_of_mem h]
        have hF := P.h_feq t ht
        rw [hk, hSelf, one_div, Real.rpow_two] at hF
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        dsimp [F]
        rw [Real.log_inv, hF, show ((-1 : ℂ) - 1) = -((2 : ℕ) : ℂ) by norm_num,
          Complex.cpow_neg, Complex.cpow_natCast]
        simp only [smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_neg]
        have hLogPow : (-(Real.log t : ℂ)) ^ n = (-1 : ℂ) ^ n * (Real.log t : ℂ) ^ n := by
          rw [← mul_pow, neg_one_mul]
        rw [hLogPow]
        field_simp [htC]
      · rw [indicator_of_notMem (hInv.not.mpr h), indicator_of_notMem h, smul_zero]
    have hSubset : Ici (1 : ℝ) ⊆ Ioi 0 := by
      intro t ht
      exact show 0 < t from (show (0 : ℝ) < 1 by norm_num).trans_le ht
    rw [hEq, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr hSubset, integral_Ici_eq_integral_Ioi, integral_const_mul]
  rw [central_derivative_eq_logMoment hP, hSplit, hLeft]
  ring

/-- A finite combination of compatible tail moments can certify an upper bound
on the central vanishing order. On t > 1 all logarithms are positive, so a
sign-controlled polynomial in log(t) can be used in the test. -/
theorem exists_nonzero_central_derivative_of_tail_moment
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    {ι : Type*} [Fintype ι] {d : ℕ} (n : ι → ℕ) (hd : ∀ i, n i ≤ d)
    (hParity : ∀ i, P.ε * (-1 : ℂ) ^ n i = 1) (c : ι → ℝ)
    (hMoment : (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0) :
    ∃ k ≤ d, iteratedDeriv k P.Λ 1 ≠ 0 := by
  by_contra! hZero
  have hInt (i : ι) : IntegrableOn (fun t ↦ Real.log t ^ n i • P.f t) (Ioi 1) :=
    (moment_integrable hP (n i)).mono_set (Ioi_subset_Ioi zero_le_one)
  have hIntRe (i : ι) :
      IntegrableOn (fun t ↦ Real.log t ^ n i * (P.f t).re) (Ioi 1) := by
    have h := (hInt i).re
    change IntegrableOn (fun t ↦ (Real.log t ^ n i • P.f t).re) (Ioi 1) at h
    simpa only [Complex.smul_re, smul_eq_mul] using h
  apply hMoment
  rw [integral_finsetSum Finset.univ (fun i _ ↦ (hIntRe i).const_mul (c i))]
  apply Finset.sum_eq_zero
  intro i _
  have h := hZero (n i) (hd i)
  rw [central_derivative_eq_tail_logMoment hP hk hSelf, hParity, show (1 : ℂ) + 1 = 2 by norm_num] at h
  have hTail : (∫ t in Ioi (1 : ℝ), Real.log t ^ n i • P.f t) = 0 :=
    (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hRe :
      (∫ t in Ioi (1 : ℝ), (Real.log t ^ n i • P.f t).re) =
        (∫ t in Ioi (1 : ℝ), Real.log t ^ n i • P.f t).re := integral_re (hInt i)
  simp only [Complex.smul_re, smul_eq_mul, hTail, Complex.zero_re] at hRe
  rw [integral_const_mul, hRe, mul_zero]

open MeasureTheory Set

theorem ellipticCompletionFactor_analyticAt_one (N : ℕ) :
    AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)) 1 := by
  have hExp : Differentiable ℂ (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2))) := by
    fun_prop
  have hGamma : AnalyticAt ℂ Complex.Gammaℂ 1 := by
    have h := (Complex.differentiable_Gammaℂ_inv.analyticAt 1).inv
      (by simp [Real.pi_ne_zero])
    change AnalyticAt ℂ (fun s : ℂ ↦ ((Complex.Gammaℂ s)⁻¹)⁻¹) 1 at h
    simpa only [inv_inv] using h
  exact (hExp.analyticAt 1).mul (hGamma.div analyticAt_const (by norm_num))

theorem ellipticCompletionFactor_one_ne_zero (N : ℕ) :
    Complex.exp (Complex.log (N : ℂ) * (1 / 2)) * (Complex.Gammaℂ 1 / 2) ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero ?_ (by norm_num))
  rw [Complex.Gammaℂ_one]
  exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem completed_reflection {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hSelf : P.g = P.f) (s : ℂ) :
    P.Λ (2 - s) = P.ε * P.Λ s := by
  have h := P.functional_equation s
  rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
  simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h



/-
H1 identifies a real self-dual weight-two Mellin kernel for the elliptic
L-series. This is the classical modularity and continuation input.

H2 supplies arithmetic root-number parity from the Mordell–Weil rank
for use with the functional equation.

H3 asks for orthogonality of the normalized tail to compatible logarithmic
powers of degree below the rank.

H4 asks for one nonzero weighted tail integral of degree at most rank plus
one, with powers restricted to the matching parity. Its proof can use
signed integral estimates. A pointwise positivity requirement would be too
strong in general, as the rank-zero newform for 203a1 changes sign on the tail.
-/

/-- Classical analytic continuation and a real self-dual Mellin model. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
      P.k = 2 ∧ P.g = P.f ∧
      P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
        (Complex.Gammaℂ s / 2)) * L ∧
      ∀ t : ℝ, 0 < t → (P.f t).im = 0

/-- Arithmetic root-number parity. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point

/-- The lower bound via orthogonality on the normalized Mellin tail. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    ∀ n < Module.finrank ℤ E.Point,
      (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
      (∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t) = 0

/-- The upper bound via one nonzero, parity-compatible weighted tail moment. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) (L : ℂ → ℂ)
    (P : WeakFEPair ℂ), 0 < N → HasseWeil.HasAnalyticContinuation E L →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L →
    (∀ t : ℝ, 0 < t → (P.f t).im = 0) →
    P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ Module.finrank ℤ E.Point + 1) ∧
      (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ Module.finrank ℤ E.Point) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro hModel hParity hLower hUpper E hE
  obtain ⟨N, L, P, hN, hL, hP, hk, hSelf, hComplete, hReal⟩ := hModel E
  have hε := hParity E N L P hN hL hP hk hSelf hComplete
  let C := fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)
  have hReflect s : (C * L) (2 - s) = (-1 : ℂ) ^ Module.finrank ℤ E.Point * (C * L) s := by
    rw [show C * L = P.Λ from hComplete.symm, ← hε]
    exact completed_reflection hP hk hSelf s
  apply (weakBSD_iff_central_derivative_window E hL
    (ellipticCompletionFactor_analyticAt_one N) (ellipticCompletionFactor_one_ne_zero N) hReflect).2
  change (∀ j < Module.finrank ℤ E.Point,
    (-1 : ℂ) ^ j = (-1 : ℂ) ^ Module.finrank ℤ E.Point → iteratedDeriv j (C * L) 1 = 0) ∧
    ∃ j ≤ Module.finrank ℤ E.Point + 1, iteratedDeriv j (C * L) 1 ≠ 0
  rw [show C * L = P.Λ from hComplete.symm]
  refine ⟨?_, ?_⟩
  · intro j hj hjp
    rw [central_derivative_eq_tail_logMoment hP hk hSelf,
      hLower E N L P hN hL hP hk hSelf hComplete hε j hj hjp, mul_zero]
  · obtain ⟨m, n, c, hn, hnp, hMoment⟩ := hUpper E N L P hN hL hP hk hSelf hComplete hReal hε
    have hCompat (i : Fin m) : P.ε * (-1 : ℂ) ^ n i = 1 := by
      rw [hε, hnp, ← mul_pow]
      norm_num
    exact exists_nonzero_central_derivative_of_tail_moment hP hk hSelf n hn hCompat c hMoment

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
