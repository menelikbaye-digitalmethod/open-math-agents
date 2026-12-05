import OMAReductions.R_Erdos311_erdos_311_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

-- Reduction Erdos311.erdos_311.R1.H2.R1 of Step H2 of Erdős Problem 311
-- Credits: @Oceanswave (R1), @Minimisthupper (Newman Tauberian core in Erdos311.delta_ge_exp),
--          Vjekoslav Kovac (unit-free equivalence, 2025), Mehtaab Sawhney (smooth/rough sum count, 2025),
--          and Will Sawin (5/6 lower bound & collision-series constant cap, 2025).

/-!
# Lossless Unit-Free & Collision-Capped Reduction of Erdős Problem 311 (`R1.H2`)

Formalizes the complete suite of known unconditional results on Erdős Problem 311 and reduces
`OMA.R_Erdos311_erdos_311_R1.H2` losslessly (`lossless_equivalence : parent ↔ H1 ∧ H2`) into two
decoupled unit-free hypotheses with **zero** shared constant `c` and **zero** `c < 1` obligation:

1. **Self-Contained Two-Sided Prime Number Theorem (`pnt_theta_and_psi_eventually`, `prime_log_sum_Ioc_eventually`)**:
   proves `(1 - ε) x ≤ ϑ(x) ≤ ψ(x) ≤ (1 + ε) x` with zero auxiliary `def`s and deduces asymptotic
   prime-log weights `∑_{aX < p ≤ bX} log p ≥ ((b - a) - η) X`.
2. **Vjekoslav Kovač's Exact Global Unit-Free Equivalence (`kovac_unit_free_min_iff`)**:
   proves for **every** `N : ℕ` and `B : ℝ` via explicit base-6 Egyptian prefix witnesses
   `A_N = {2·6^j, 3·6^j : j ≤ r} ∪ {6^{r+1} + 1}` (`0 < 1 - ∑_{A_N} 1/n < 1/N`) that bounding all
   non-unit subset sums below by `B` is equivalent to bounding all unit-free subset sums below by `B`.
3. **Mehtaab Sawhney's Subexponential Distinct-Sums Theorem (`sawhney_distinct_sums_subexponential`)**:
   splits `{1, ..., N}` into `(N / K)`-smooth and rough integers to prove unconditionally that for
   every `η > 0` and large `N`, `|{∑_{n ∈ A} 1/n : A ⊆ {1, ..., N}}| ≤ exp (η * N)` (`e^{o(N)}`).
4. **Will Sawin's Unconditional `5/6` Bound & Collision-Series Constant Cap (`unconditional_sawin_five_sixths_bound`, `unconditional_sawin_collision_cap`, `unconditional_sawin_constant_le_111_div_160`)**:
   - Proves unconditionally via 3-denominator prime cancellation on `(N/2, N]` that infinitely many
     `N` satisfy `|1 - ∑_{n ∈ A} 1/n| ≥ exp (-(5/6 + ε) * N)` for all non-unit `A ⊆ {1, ..., N}`.
   - Proves via uniform quotient intervals `p ∈ (X/(ℓ+1), X/ℓ]` and Cauchy–Schwarz collision fibers
     that any rate `c > 0` obeys `c ≤ 1 - ∑_{ℓ=1}^L 1 / (ℓ(ℓ+1)|Σ_ℓ|)` for every `L ≥ 1`, and
     evaluates `|Σ_ℓ| = 2^ℓ` for `1 ≤ ℓ ≤ 5` to establish `c ≤ 111 / 160 = 0.69375 < 1` automatically.
5. **Lossless Bidirectional Split (`H1` `liminf > 0` & `H2` `limsup ≤ liminf`)**:
   discharges `c < 1` unconditionally and splits `OMA.R_Erdos311_erdos_311_R1.H2` into unit-free
   exponential proximity (`H1`) and unit-free asymptotic oscillation vanishing (`H2`).
-/

namespace OMA.R_Erdos311_erdos_311_R1_H2_R1

open scoped Real Classical
open Complex Filter Topology MeasureTheory Finset

lemma isOpen_zeta_dom :
    IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) ≠ 0 ∧ z + 1 ≠ 0} := by
  have hcont : Continuous (fun z : ℂ => DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous.comp
      (continuous_id.add continuous_const)
  exact (isOpen_ne.preimage hcont).inter (isOpen_ne.preimage (continuous_id.add continuous_const))

lemma re_nonneg_subset_zeta_dom :
    {z : ℂ | 0 ≤ z.re} ⊆ {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) ≠ 0 ∧ z + 1 ≠ 0} := by
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have hre : 1 ≤ (z + 1).re := by simp [hz]
  have hs0 : z + 1 ≠ 0 := by
    intro h
    have : (z + 1).re = 0 := by rw [h]; simp
    linarith
  refine ⟨?_, hs0⟩
  rcases eq_or_ne (z + 1) 1 with h1 | h1
  · rw [h1]
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hre)

lemma differentiableOn_zeta_G :
    DifferentiableOn ℂ
      (fun z : ℂ => (-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (z + 1) /
        DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) - 1) / (z + 1))
      {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) ≠ 0 ∧ z + 1 ≠ 0} := by
  have hL : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hdL : Differentiable ℂ (deriv (DirichletCharacter.LFunctionTrivChar₁ 1)) := hL.deriv
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ (fun w : ℂ => deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (w + 1)) z :=
    ((hdL (z + 1)).hasDerivAt.comp_add_const z 1).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ 1 (w + 1)) z :=
    ((hL (z + 1)).hasDerivAt.comp_add_const z 1).differentiableAt
  have hPhi : DifferentiableAt ℂ
      (fun w : ℂ => -deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (w + 1) /
        DirichletCharacter.LFunctionTrivChar₁ 1 (w + 1)) z :=
    h1.neg.div h2 hz.1
  exact (hPhi.sub (differentiableAt_const 1)).div (differentiableAt_id.add (differentiableAt_const 1)) hz.2

lemma zeta_G_eq_LSeries {z : ℂ} (hz : 0 < z.re) :
    (-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (z + 1) /
      DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) - 1) / (z + 1) =
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) / (z + 1) - 1 / z := by
  have hs_re : 1 < (z + 1).re := by simp [hz]
  have hs1 : z + 1 ≠ 1 := by
    intro h
    have hre : (z + 1).re = 1 := by rw [h]; simp
    linarith
  have hs0 : z + 1 ≠ 0 := by
    intro h
    have hre : (z + 1).re = 0 := by rw [h]; simp
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hzeta : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hLmod : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  have hPhi : -deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (z + 1) /
      DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) - 1 / z := by
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      hLmod, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re]
    have hsub : z + 1 - 1 = z := add_sub_cancel_right z 1
    rw [hsub]
    field_simp [hz0, hzeta]
    ring
  rw [hPhi]
  field_simp [hs0, hz0]
  ring

lemma f_psi_measurable :
    Measurable (fun t : ℝ => Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1) :=
  ((Real.continuous_exp.comp continuous_neg).measurable.mul
    (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)).sub measurable_const

lemma f_psi_abs_le {t : ℝ} :
    |Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1| ≤ Real.log 4 + 4 := by
  have h0 : 0 ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) :=
    mul_nonneg (Real.exp_nonneg _) (Chebyshev.psi_nonneg _)
  have h1 : Real.exp (-t) * Chebyshev.psi (Real.exp t) ≤ Real.log 4 + 4 := by
    have hpsi := Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t)
    calc Real.exp (-t) * Chebyshev.psi (Real.exp t)
        ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) := by gcongr
      _ = Real.log 4 + 4 := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

lemma integrableOn_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi a) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
      (volume.restrict (Set.Ioi a)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp ((-z.re) * t) := fun t => by
    rw [Complex.norm_exp]
    simp
  have hint : IntegrableOn (fun t : ℝ => Real.exp ((-z.re) * t)) (Set.Ioi a) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) a
  exact hint.mono' hmeas (Filter.Eventually.of_forall fun t => by rw [hnorm])

lemma integral_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    ∫ t in Set.Ioi a, Complex.exp (-z * (t : ℂ)) = Complex.exp (-z * (a : ℂ)) / z := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-z * (x : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t := h1.cexp
    have h3 : HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z)
        (-(Complex.exp (-z * (t : ℂ)) * (-z)) / z) t := (h2.neg).div_const z
    have h4 : -(Complex.exp (-z * (t : ℂ)) * (-z)) / z = Complex.exp (-z * (t : ℂ)) := by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hz0]
    exact h4 ▸ h3
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖-Complex.exp (-z * (x : ℂ)) / z‖) =
        fun x : ℝ => Real.exp ((-z.re) * x) / ‖z‖ := by
      ext x
      rw [norm_div, norm_neg, Complex.norm_exp]
      simp
    rw [hnorm]
    have hexp : Tendsto (fun x : ℝ => Real.exp ((-z.re) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id)
    simpa using hexp.div_const ‖z‖
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_cexp_neg_mul_Ioi hz a) htend]
  ring

lemma integral_psi_cexp_Ioi {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s / s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs_ne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  let u : ℕ → ℝ → ℂ := fun n t =>
    if 1 ≤ n ∧ Real.log n ≤ t then (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ))
    else 0
  have hu_eq : ∀ n : ℕ, 1 ≤ n →
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        u n t = (Set.Ioi (Real.log n)).indicator
          (fun t => (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ))) t := by
    intro n hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ Real.log n := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht htn
    simp only [u, hn, true_and, Set.indicator, Set.mem_Ioi]
    by_cases hlt : Real.log n < t
    · simp [hlt, hlt.le]
    · have hle : ¬ Real.log n ≤ t := fun h => hlt (lt_of_le_of_ne h htn.symm)
      simp [hlt, hle]
  have hu_int : ∀ n : ℕ, Integrable (u n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hu0 : u 0 = 0 := by ext t; simp [u]
      rw [hu0]
      exact integrable_zero _ _ _
    · have h1 : IntegrableOn (fun t : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ)))
          (Set.Ioi (Real.log n)) volume :=
        (integrableOn_cexp_neg_mul_Ioi hs0 (Real.log n)).const_mul _
      have h2 : Integrable ((Set.Ioi (Real.log n)).indicator
          (fun t : ℝ => (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ))))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (h1.integrable_indicator measurableSet_Ioi).restrict
      exact h2.congr (Filter.EventuallyEq.symm (hu_eq n hn))
  have hu_integral : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), u n t =
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n / s := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    · have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      have hsub : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hlog_nonneg
      rw [integral_congr_ae (hu_eq n hn), integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_self_of_subset_left hsub,
        integral_const_mul, integral_cexp_neg_mul_Ioi hs0 (Real.log n)]
      rw [LSeries.term_of_ne_zero hn.ne']
      have hcpow : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'), ← Complex.exp_neg,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
        congr 1
        ring
      rw [hcpow]
      simp [div_eq_mul_inv, mul_assoc, mul_comm]
  have hu_norm_integral : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖u n t‖ =
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ / s.re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    · have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      have hsub : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hlog_nonneg
      have hnorm_ae : (fun t => ‖u n t‖) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (Set.Ioi (Real.log n)).indicator
            (fun t => ArithmeticFunction.vonMangoldt n * Real.exp ((-s.re) * t)) := by
        filter_upwards [hu_eq n hn] with t ht
        rw [ht]
        by_cases hmem : t ∈ Set.Ioi (Real.log n)
        · simp only [Set.indicator_of_mem hmem, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
          simp
        · simp [Set.indicator_of_notMem hmem]
      rw [integral_congr_ae hnorm_ae, integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_self_of_subset_left hsub,
        integral_const_mul]
      have hreal_int : ∫ t in Set.Ioi (Real.log (n : ℝ)), Real.exp ((-s.re) * t) =
          Real.exp ((-s.re) * Real.log (n : ℝ)) / s.re := by
        have h := congrArg Complex.re (integral_cexp_neg_mul_Ioi (z := (s.re : ℂ)) (by simpa using hs0) (Real.log n))
        have hre_int : (∫ t in Set.Ioi (Real.log (n : ℝ)), Complex.exp (-(s.re : ℂ) * (t : ℂ))).re =
            ∫ t in Set.Ioi (Real.log (n : ℝ)), Real.exp ((-s.re) * t) := by
          have hc := Complex.reCLM.integral_comp_comm (integrableOn_cexp_neg_mul_Ioi (z := (s.re : ℂ)) (by simpa using hs0) (Real.log n))
          have h1 : (∫ t in Set.Ioi (Real.log (n : ℝ)), Complex.reCLM (Complex.exp (-(s.re : ℂ) * (t : ℂ)))) =
              ∫ t in Set.Ioi (Real.log (n : ℝ)), Real.exp ((-s.re) * t) := by
            congr 1 with t
            rw [Complex.reCLM_apply,
              show -(s.re : ℂ) * (t : ℂ) = (((-s.re) * t : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, Complex.ofReal_re]
          rw [← h1, hc, Complex.reCLM_apply]
        rw [hre_int] at h
        rw [h, show -(s.re : ℂ) * (Real.log (n : ℝ) : ℂ) = (((-s.re) * Real.log (n : ℝ) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hreal_int, LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_re_ne_zero n hs0.ne']
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show Real.exp ((-s.re) * Real.log (n : ℝ)) = ((n : ℝ) ^ s.re)⁻¹ by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1; ring]
      ring
  have hsum_norm : Summable (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖u n t‖) := by
    simp_rw [hu_norm_integral]
    exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.div_const s.re
  have htsum_eq := integral_tsum_of_summable_integral_norm hu_int hsum_norm
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∑' n : ℕ, u n t = (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) := by
    intro t ht
    have hsupp : ∀ n : ℕ, n ∉ Ioc 0 ⌊Real.exp t⌋₊ → u n t = 0 := by
      intro n hn
      simp only [u, ite_eq_right_iff]
      intro ⟨hn1, hlog⟩
      exfalso
      apply hn
      rw [mem_Ioc]
      refine ⟨hn1, Nat.le_floor ?_⟩
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rwa [← Real.log_le_iff_le_exp hnpos]
    rw [tsum_eq_sum hsupp]
    have hsum_eq : ∑ n ∈ Ioc 0 ⌊Real.exp t⌋₊, u n t =
        ∑ n ∈ Ioc 0 ⌊Real.exp t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-s * (t : ℂ)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [mem_Ioc] at hn
      have hlog : Real.log (n : ℝ) ≤ t := by
        rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn.1)]
        exact (Nat.le_floor_iff (Real.exp_nonneg t)).mp hn.2
      have hcond : 1 ≤ n ∧ Real.log (n : ℝ) ≤ t := ⟨hn.1, hlog⟩
      simp only [u, hcond, and_self, ↓reduceIte]
    rw [hsum_eq, ← sum_mul, Chebyshev.psi]
    simp
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, u n t =
      ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => hpt t ht
  rw [← hcongr, ← htsum_eq]
  simp_rw [hu_integral, tsum_div_const]
  rfl

lemma zeta_G_eq_laplace {z : ℂ} (hz : 0 < z.re) :
    (-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (z + 1) /
      DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) - 1) / (z + 1) =
    ∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) := by
  have hs : 1 < (z + 1).re := by simp [hz]
  rw [zeta_G_eq_LSeries hz, ← integral_psi_cexp_Ioi hs]
  have h1 : IntegrableOn (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((Complex.continuous_ofReal.measurable.comp
        (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
    have hdom : IntegrableOn (fun t : ℝ => (Real.log 4 + 4) * Real.exp ((-z.re) * t)) (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Complex.norm_exp]
    have hre : (-(z + 1) * (t : ℂ)).re = (-z.re) * t - t := by simp; ring
    rw [hre, Real.exp_sub]
    calc Chebyshev.psi (Real.exp t) * (Real.exp ((-z.re) * t) / Real.exp t)
        = (Chebyshev.psi (Real.exp t) / Real.exp t) * Real.exp ((-z.re) * t) := by ring
      _ ≤ (Real.log 4 + 4) * Real.exp ((-z.re) * t) := by
          gcongr
          rw [div_le_iff₀ (Real.exp_pos t)]
          exact Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t)
  have h2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_cexp_neg_mul_Ioi hz 0
  have h2val : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = 1 / z := by
    simpa using integral_cexp_neg_mul_Ioi hz 0
  rw [← h2val, ← integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_one, sub_mul, one_mul]
  congr 1
  rw [mul_comm (Complex.exp (-(t : ℂ))), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/- Part 4: Newman's Analytic Theorem -/

lemma differentiable_laplaceTrunc {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable f) (hf_bound : ∀ t ≥ 0, |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ ((fun z : ℂ => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)))) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * Complex.exp (-z * (t : ℂ))
  let s : Set ℂ := Metric.ball z₀ 1
  let bound : ℝ → ℝ := fun _ => T * B * Real.exp ((‖z₀‖ + 1) * T)
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 T)) := fun z =>
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hdom : IntegrableOn (fun _ : ℝ => B * Real.exp (‖z₀‖ * T)) (Set.Ioc 0 T) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' (by simpa [Set.uIoc_of_le hT] using hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      have : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
      rw [this]
      calc -z₀.re * t ≤ |z₀.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs z₀.re) ht.1.le
        _ ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z₀) ht.1.le
        _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z₀)
    exact mul_le_mul (hf_bound t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hB.le
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 T)) :=
    (((Complex.continuous_ofReal.measurable.neg).mul (Complex.continuous_ofReal.measurable.comp hf_meas)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ s, ‖F' z t‖ ≤ bound t := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [Set.uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have : ‖z - z₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have htri := norm_add_le (z - z₀) z₀
      simp only [sub_add_cancel] at htri
      linarith
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      have : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [this]
      calc -z.re * t ≤ |z.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs z.re) ht.1.le
        _ ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) ht.1.le
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hz_norm ht.2 ht.1.le (by positivity)
    have h1 : t * |f t| ≤ T * B := mul_le_mul ht.2 (hf_bound t ht.1.le) (abs_nonneg _) hT
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (mul_nonneg hT hB.le)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ s, HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t _ z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => (f t : ℂ) * Complex.exp (-w * (t : ℂ)))
        ((f t : ℂ) * (Complex.exp (-z * (t : ℂ)) * -(t : ℂ))) z := h1.cexp.const_mul _
    convert h2 using 1
    simp only [F']
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.differentiableAt

lemma exists_delta_rect_subset {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U) {R : ℝ} (hR : 0 < R) :
    ∃ δ > 0, (Set.Icc (-δ) R) ×ℂ (Set.Icc (-R) R) ⊆ U := by
  let K : Set ℂ := Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ U := fun z hz => hU_sub hz.1.1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_compact.exists_thickening_subset_open hU_open hK_sub
  refine ⟨δ / 2, half_pos hδ_pos, fun z hz => hδ_sub ?_⟩
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt 0 z.re with hre | hre
  · exact ⟨z, ⟨⟨hre, hz.1.2⟩, hz.2⟩, by simp [hδ_pos]⟩
  · refine ⟨(z.im : ℂ) * I, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp [hR.le]
      · simpa using hz.2
    · rw [Complex.dist_eq]
      have hsub : z - (z.im : ℂ) * I = (z.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
      linarith [hz.1.1]

/-- Key algebraic norm identity on the circle `z = R * exp(θ * I)`:
`(I * z) * (1 / z + z / R^2) = I * exp(θ * I) * (2 * cos θ)`. -/
lemma circle_kernel_eq (R θ : ℝ) (hR : 0 < R) :
    (I * (R * Complex.exp ((θ : ℂ) * I))) *
      (1 / (R * Complex.exp ((θ : ℂ) * I)) + (R * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) =
    I * Complex.exp ((θ : ℂ) * I) * (2 * (Real.cos θ : ℂ)) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp0 : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : (2 : ℂ) * (Real.cos θ : ℂ) = Complex.exp ((θ : ℂ) * I) + Complex.exp (-((θ : ℂ) * I)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have : -((θ : ℂ) * I) = -(θ : ℂ) * I := by ring
    rw [this]
    ring
  rw [hcos]
  field_simp [hR0, hexp0]
  rw [mul_add, ← sq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, add_comm]

lemma norm_circle_kernel (R θ : ℝ) (hR : 0 < R) :
    ‖(I * (R * Complex.exp ((θ : ℂ) * I))) *
      (1 / (R * Complex.exp ((θ : ℂ) * I)) + (R * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2)‖ =
    2 * |Real.cos θ| := by
  rw [circle_kernel_eq R θ hR, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs]

lemma integral_comp_exp_complex {g : ℝ → ℂ} {a b : ℝ}
    (hg : ContinuousOn g (Set.uIcc (Real.exp a) (Real.exp b))) :
    (∫ x : ℝ in a..b, g (Real.exp x) * (Real.exp x : ℂ)) =
      ∫ u : ℝ in Real.exp a..Real.exp b, g u := by
  have hge_cont : ContinuousOn (fun x : ℝ => g (Real.exp x) * (Real.exp x : ℂ)) (Set.uIcc a b) := by
    refine (hg.comp Real.continuous_exp.continuousOn fun x hx => ?_).mul
      (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hx
      rw [Set.uIcc_of_le (Real.exp_le_exp.mpr hab)]
      exact ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
    · rw [Set.uIcc_of_ge hba] at hx
      rw [Set.uIcc_of_ge (Real.exp_le_exp.mpr hba)]
      exact ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
  have hint1 : IntervalIntegrable (fun x : ℝ => g (Real.exp x) * (Real.exp x : ℂ)) volume a b :=
    hge_cont.intervalIntegrable
  have hint2 : IntervalIntegrable g volume (Real.exp a) (Real.exp b) := hg.intervalIntegrable
  have himg : Real.exp '' Set.uIcc a b ⊆ Set.uIcc (Real.exp a) (Real.exp b) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hx
      rw [Set.uIcc_of_le (Real.exp_le_exp.mpr hab)]
      exact ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
    · rw [Set.uIcc_of_ge hba] at hx
      rw [Set.uIcc_of_ge (Real.exp_le_exp.mpr hba)]
      exact ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
  apply Complex.ext
  · have hre1 := Complex.reCLM.intervalIntegral_comp_comm hint1
    have hre2 := Complex.reCLM.intervalIntegral_comp_comm hint2
    simp only [Complex.reCLM_apply] at hre1 hre2
    rw [← hre1, ← hre2]
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := Real.exp) (f' := Real.exp) (g := fun u => (g u).re)
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
      ((Complex.continuous_re.comp_continuousOn hg).mono himg)
    refine Eq.trans ?_ hcomp
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Complex.exp_ofReal_re, mul_comm]
  · have him1 := Complex.imCLM.intervalIntegral_comp_comm hint1
    have him2 := Complex.imCLM.intervalIntegral_comp_comm hint2
    simp only [Complex.imCLM_apply] at him1 him2
    rw [← him1, ← him2]
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := Real.exp) (f' := Real.exp) (g := fun u => (g u).im)
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
      ((Complex.continuous_im.comp_continuousOn hg).mono himg)
    refine Eq.trans ?_ hcomp
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Complex.exp_ofReal_re, mul_comm]

lemma inv_left_rect_integral {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    -(∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I)) = -(I * (π : ℂ)) := by
  have hbot : ∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      Complex.log (-(((0 : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      Complex.log (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.log (-((x : ℂ) + ((-R : ℝ) : ℂ) * I))) (fun x _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) + ((-R : ℝ) : ℂ) * I)) (-1 : ℂ) x :=
        ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (((-R : ℝ) : ℂ) * I)).fun_neg
      have hslit : -((x : ℂ) + ((-R : ℝ) : ℂ) * I) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        right
        simp [hR.ne']
      have h2 := h1.clog_real hslit
      have heq : (-1 : ℂ) / -((x : ℂ) + ((-R : ℝ) : ℂ) * I) = (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
        rw [div_neg, neg_div, neg_neg]
      exact heq ▸ h2
    · refine ContinuousOn.intervalIntegrable ?_
      intro x _
      refine (continuousAt_const.div ?_ ?_).continuousWithinAt
      · exact (Complex.continuous_ofReal.add continuous_const).continuousAt
      · intro h; have := congrArg Complex.im h; simp [hR.ne'] at this
  have htop : ∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I) =
      Complex.log (-(((0 : ℝ) : ℂ) + (R : ℂ) * I)) -
      Complex.log (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.log (-((x : ℂ) + (R : ℂ) * I))) (fun x _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) + (R : ℂ) * I)) (-1 : ℂ) x :=
        ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((R : ℂ) * I)).fun_neg
      have hslit : -((x : ℂ) + (R : ℂ) * I) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        right
        simp [hR.ne']
      have h2 := h1.clog_real hslit
      have heq : (-1 : ℂ) / -((x : ℂ) + (R : ℂ) * I) = (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I) := by
        rw [div_neg, neg_div, neg_neg]
      exact heq ▸ h2
    · refine ContinuousOn.intervalIntegrable ?_
      intro x _
      refine (continuousAt_const.div ?_ ?_).continuousWithinAt
      · exact (Complex.continuous_ofReal.add continuous_const).continuousAt
      · intro h; have := congrArg Complex.im h; simp [hR.ne'] at this
  have hleft : I * (∫ y : ℝ in (-R)..R, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
      Complex.log (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I)) -
      Complex.log (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => Complex.log (-(((-δ : ℝ) : ℂ) + (y : ℂ) * I))) (fun y _ => ?_) ?_
    · have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) y :=
        (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      have h1 : HasDerivAt (fun t : ℝ => -(((-δ : ℝ) : ℂ) + (t : ℂ) * I)) (-I) y := by
        simpa using (h0.const_add ((-δ : ℝ) : ℂ)).fun_neg
      have hslit : -(((-δ : ℝ) : ℂ) + (y : ℂ) * I) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        simp [hδ]
      have h2 := h1.clog_real hslit
      have heq : (-I) / -(((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
          I * ((1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
        rw [div_neg, neg_div, neg_neg, mul_one_div]
      exact heq ▸ h2
    · refine ContinuousOn.intervalIntegrable ?_
      intro y _
      refine (continuousAt_const.mul (continuousAt_const.div ?_ ?_)).continuousWithinAt
      · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      · intro h; have := congrArg Complex.re h; simp [hδ.ne'] at this
  rw [hbot, htop, hleft]
  have htel :
      -(Complex.log (-(((0 : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        Complex.log (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I))) +
      (Complex.log (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I)) -
        Complex.log (-(((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I))) +
      (Complex.log (-(((0 : ℝ) : ℂ) + (R : ℂ) * I)) -
        Complex.log (-(((-δ : ℝ) : ℂ) + (R : ℂ) * I))) =
      Complex.log (-((R : ℂ) * I)) - Complex.log ((R : ℂ) * I) := by
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, neg_mul, neg_neg]
    ring
  rw [htel]
  have hlog_pos : Complex.log ((R : ℂ) * I) = (Real.log R : ℂ) + (π / 2 : ℝ) * I := by
    rw [Complex.log_ofReal_mul hR I_ne_zero, Complex.log_I]
    push_cast
    ring
  have hlog_neg : Complex.log (-((R : ℂ) * I)) = (Real.log R : ℂ) - (π / 2 : ℝ) * I := by
    rw [show -((R : ℂ) * I) = (R : ℂ) * (-I) by ring,
      Complex.log_ofReal_mul hR (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I]
    push_cast
    ring
  rw [hlog_pos, hlog_neg]
  push_cast
  ring

lemma contour_formula_G {G : ℂ → ℂ} {U : Set ℂ} {R δ T : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hU_open : IsOpen U)
    (hrect : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hG_diff : DifferentiableOn ℂ G U) :
    let H_G : ℂ → ℂ := fun z => G z * Complex.exp (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    (2 * (π : ℂ) * I) * G 0 =
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I))) -
      (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
        I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))) := by
  intro H_G
  have h0_mem : (0 : ℂ) ∈ U := hrect ⟨⟨by simp; linarith, by simp; exact hR.le⟩,
    ⟨by simp; linarith, by simp; exact hR.le⟩⟩
  let g_exp : ℂ → ℂ := fun w => G w * Complex.exp (w * (T : ℂ))
  have hg_diff : DifferentiableOn ℂ g_exp U :=
    hG_diff.mul ((differentiable_id.mul (differentiable_const (T : ℂ))).cexp.differentiableOn)
  have hg0_diff : DifferentiableAt ℂ g_exp 0 := hg_diff.differentiableAt (hU_open.mem_nhds h0_mem)
  let F : ℂ → ℂ := Function.update
    (fun z => (g_exp z - G 0) / z + g_exp z * z / (R : ℂ) ^ 2) 0 (deriv g_exp 0)
  have hF_of_ne : ∀ z : ℂ, z ≠ 0 → F z = H_G z - G 0 / z := by
    intro z hz
    simp only [F, Function.update_of_ne hz, H_G, g_exp]
    field_simp [hz, Complex.ofReal_ne_zero.mpr hR.ne']
    ring
  have hF_cont : ContinuousOn F U := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : Tendsto (fun w : ℂ => (g_exp w - g_exp 0) / w) (𝓝[≠] 0) (𝓝 (deriv g_exp 0)) :=
        hg0_diff.hasDerivAt.tendsto_slope_zero.congr fun w => by
          simp [zero_add, smul_eq_mul, inv_mul_eq_div]
      have h2 : Tendsto (fun w : ℂ => g_exp w * w / (R : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℂ => g_exp w * w / (R : ℂ) ^ 2) 0 :=
          (hg0_diff.continuousAt.mul continuousAt_id).div_const _
        have hc' : Tendsto (fun w : ℂ => g_exp w * w / (R : ℂ) ^ 2) (𝓝[≠] 0)
            (𝓝 (g_exp 0 * 0 / (R : ℂ) ^ 2)) := hc.continuousWithinAt
        simpa using hc'
      have h3 : Tendsto (fun w : ℂ => (g_exp w - G 0) / w + g_exp w * w / (R : ℂ) ^ 2)
          (𝓝[≠] 0) (𝓝 (deriv g_exp 0 + 0)) := by
        have h1' : Tendsto (fun w : ℂ => (g_exp w - G 0) / w) (𝓝[≠] 0) (𝓝 (deriv g_exp 0)) := by
          simpa [g_exp] using h1
        exact h1'.add h2
      rw [add_zero] at h3
      refine continuousWithinAt_compl_self.mp ?_
      have hF0 : F 0 = deriv g_exp 0 := by simp [F]
      rw [ContinuousWithinAt, hF0]
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [F, Function.update_of_ne hw]
    · refine ContinuousAt.continuousWithinAt ?_
      have hg_at : DifferentiableAt ℂ g_exp z := hg_diff.differentiableAt (hU_open.mem_nhds hz)
      have hcont_at : ContinuousAt (fun w => (g_exp w - G 0) / w + g_exp w * w / (R : ℂ) ^ 2) z :=
        ((hg_at.continuousAt.sub continuousAt_const).div continuousAt_id hz0).add
          ((hg_at.continuousAt.mul continuousAt_id).div_const _)
      refine hcont_at.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp only [F, Function.update_of_ne hw]
  have hF_diff : ∀ z ∈ U \ {0}, DifferentiableAt ℂ F z := by
    intro z ⟨hzU, hz0⟩
    have hg_at : DifferentiableAt ℂ g_exp z := hg_diff.differentiableAt (hU_open.mem_nhds hzU)
    have hd : DifferentiableAt ℂ (fun w => (g_exp w - G 0) / w + g_exp w * w / (R : ℂ) ^ 2) z :=
      ((hg_at.sub (differentiableAt_const _)).div differentiableAt_id hz0).add
        ((hg_at.mul differentiableAt_id).div_const _)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp only [F, Function.update_of_ne hw]
  -- Step 1: Left rectangle `[-δ, 0] × [-R, R]`
  have hrect_left :
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
    let z₁ : ℂ := ⟨-δ, -R⟩
    let w₁ : ℂ := ⟨0, R⟩
    have hsub1 : Set.uIcc z₁.re w₁.re ×ℂ Set.uIcc z₁.im w₁.im ⊆ U := by
      intro z hz
      apply hrect
      simp only [z₁, w₁, Set.uIcc_of_le (show -δ ≤ 0 by linarith),
        Set.uIcc_of_le (show -R ≤ R by linarith)] at hz
      exact ⟨⟨hz.1.1, hz.1.2.trans hR.le⟩, hz.2⟩
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable F z₁ w₁ {0}
      (Set.countable_singleton 0) (hF_cont.mono hsub1) (fun z hz => hF_diff z ⟨hsub1 ⟨?_, ?_⟩, hz.2⟩)
    · simpa [z₁, w₁, smul_eq_mul] using h
    · exact Set.Ioo_subset_Icc_self (by simpa [Set.uIcc] using hz.1.1)
    · exact Set.Ioo_subset_Icc_self (by simpa [Set.uIcc] using hz.1.2)
  -- Step 2: Right semicircle via polar rectangle `[log ε, log R] × [-π/2, π/2]`, sending `ε → 0⁺`
  have hsemi :
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I))) =
      I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) := by
    -- For each `ε ∈ (0, R)`, Cauchy-Goursat on `[log ε, log R] × [-π/2, π/2]` applied to `w ↦ F (exp w) * exp w`
    have h_eps : ∀ ε : ℝ, 0 < ε → ε < R →
        (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I))) -
        (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (ε * Complex.exp ((θ : ℂ) * I))) * F (ε * Complex.exp ((θ : ℂ) * I))) =
        I * (∫ y : ℝ in (-R)..(-ε), F ((y : ℂ) * I)) + I * (∫ y : ℝ in ε..R, F ((y : ℂ) * I)) := by
      intro ε hε hεR
      let z₂ : ℂ := ⟨Real.log ε, -π / 2⟩
      let w₂ : ℂ := ⟨Real.log R, π / 2⟩
      let g_pol : ℂ → ℂ := fun w => F (Complex.exp w) * Complex.exp w
      have hpol_mem : ∀ w ∈ Set.uIcc z₂.re w₂.re ×ℂ Set.uIcc z₂.im w₂.im, Complex.exp w ∈ U \ {0} := by
        intro w hw
        have hre_le : Real.log ε ≤ Real.log R := Real.log_le_log hε hεR.le
        have him_le : -π / 2 ≤ π / 2 := by linarith [Real.pi_pos]
        simp only [z₂, w₂, Set.uIcc_of_le hre_le, Set.uIcc_of_le him_le] at hw
        refine ⟨hrect ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Complex.exp_ne_zero w⟩
        · have hcos : 0 ≤ Real.cos w.im := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hw.2.1], hw.2.2⟩
          rw [Complex.exp_re]
          linarith [mul_nonneg (Real.exp_nonneg w.re) hcos]
        · rw [Complex.exp_re]
          calc Real.exp w.re * Real.cos w.im ≤ Real.exp w.re * 1 :=
                mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_nonneg _)
            _ ≤ Real.exp (Real.log R) := by rw [mul_one]; exact Real.exp_le_exp.mpr hw.1.2
            _ = R := Real.exp_log hR
        · rw [Complex.exp_im]
          have h1 : -1 ≤ Real.sin w.im := Real.neg_one_le_sin _
          have h2 : Real.exp w.re ≤ R := (Real.exp_le_exp.mpr hw.1.2).trans_eq (Real.exp_log hR)
          nlinarith [Real.exp_nonneg w.re]
        · rw [Complex.exp_im]
          have h1 : Real.sin w.im ≤ 1 := Real.sin_le_one _
          have h2 : Real.exp w.re ≤ R := (Real.exp_le_exp.mpr hw.1.2).trans_eq (Real.exp_log hR)
          nlinarith [Real.exp_nonneg w.re]
      have hpol_diff : DifferentiableOn ℂ g_pol (Set.uIcc z₂.re w₂.re ×ℂ Set.uIcc z₂.im w₂.im) := by
        intro w hw
        have hm := hpol_mem w hw
        exact ((hF_diff _ hm).comp w (Complex.differentiableAt_exp)).mul
          Complex.differentiableAt_exp |>.differentiableWithinAt
      have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g_pol z₂ w₂ hpol_diff
      simp only [z₂, w₂, smul_eq_mul] at hcg
      -- Rewrite each of the 4 sides
      have hbot : (∫ x : ℝ in Real.log ε..Real.log R, g_pol ((x : ℂ) + ((-π / 2 : ℝ) : ℂ) * I)) =
          -I * (∫ y : ℝ in (-R)..(-ε), F ((y : ℂ) * I)) := by
        have hstep1 : (∫ x : ℝ in Real.log ε..Real.log R, g_pol ((x : ℂ) + ((-π / 2 : ℝ) : ℂ) * I)) =
            ∫ x : ℝ in Real.log ε..Real.log R, (-I) * (F ((-Real.exp x : ℝ) * I) * (Real.exp x : ℂ)) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          simp only [g_pol, Complex.exp_add]
          have hpi : Complex.exp (((-π / 2 : ℝ) : ℂ) * I) = -I := by
            rw [show (((-π / 2 : ℝ) : ℂ) * I) = -((π / 2 : ℂ) * I) by push_cast; ring,
              Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
          rw [hpi, ← Complex.ofReal_exp]
          push_cast
          ring
        rw [hstep1, intervalIntegral.integral_const_mul]
        congr 1
        have hsub_exp : (∫ x : ℝ in Real.log ε..Real.log R, F ((-Real.exp x : ℝ) * I) * (Real.exp x : ℂ)) =
            ∫ u : ℝ in ε..R, F ((-u : ℝ) * I) := by
          have hcomp := integral_comp_exp_complex (g := fun u : ℝ => F ((-u : ℝ) * I))
            (a := Real.log ε) (b := Real.log R) (by
              rw [Real.exp_log hε, Real.exp_log hR, Set.uIcc_of_le hεR.le]
              refine hF_cont.comp ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const).continuousOn
                fun u hu => hrect ⟨⟨by simp; linarith, by simp; exact hR.le⟩, ?_⟩
              exact ⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩)
          simpa [Real.exp_log hε, Real.exp_log hR] using hcomp
        rw [hsub_exp]
        have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => F ((y : ℂ) * I)) (a := ε) (b := R)
        simpa using hneg
      have htop : (∫ x : ℝ in Real.log ε..Real.log R, g_pol ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I)) =
          I * (∫ y : ℝ in ε..R, F ((y : ℂ) * I)) := by
        have hstep1 : (∫ x : ℝ in Real.log ε..Real.log R, g_pol ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * I)) =
            ∫ x : ℝ in Real.log ε..Real.log R, I * (F ((Real.exp x : ℝ) * I) * (Real.exp x : ℂ)) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          simp only [g_pol, Complex.exp_add]
          have hpi : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
            rw [Complex.exp_mul_I]
            simp
          rw [hpi, ← Complex.ofReal_exp]
          ring
        rw [hstep1, intervalIntegral.integral_const_mul]
        congr 1
        have hcomp := integral_comp_exp_complex (g := fun u : ℝ => F ((u : ℂ) * I))
          (a := Real.log ε) (b := Real.log R) (by
            rw [Real.exp_log hε, Real.exp_log hR, Set.uIcc_of_le hεR.le]
            refine hF_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
              fun u hu => hrect ⟨⟨by simp; linarith, by simp; exact hR.le⟩, ?_⟩
            exact ⟨by simp; linarith [hu.1], by simp; exact hu.2⟩)
        simpa [Real.exp_log hε, Real.exp_log hR] using hcomp
      have hright : I * (∫ θ : ℝ in (-π / 2)..(π / 2), g_pol ((Real.log R : ℂ) + (θ : ℂ) * I)) =
          ∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [g_pol, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
        ring
      have hleft : I * (∫ θ : ℝ in (-π / 2)..(π / 2), g_pol ((Real.log ε : ℂ) + (θ : ℂ) * I)) =
          ∫ θ : ℝ in (-π / 2)..(π / 2), (I * (ε * Complex.exp ((θ : ℂ) * I))) * F (ε * Complex.exp ((θ : ℂ) * I)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [g_pol, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hε]
        ring
      rw [hbot, htop, hright, hleft] at hcg
      linear_combination hcg
    -- Take limit as `ε → 0⁺`
    have hK_comp : IsCompact (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF_cont.mono hrect)
    have hM_nonneg : 0 ≤ M := by
      have h0 := hM 0 ⟨⟨by simp; linarith, by simp; exact hR.le⟩,
        ⟨by simp; linarith, by simp; exact hR.le⟩⟩
      exact (norm_nonneg _).trans h0
    have hcont_axis : ContinuousOn (fun y : ℝ => F ((y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hF_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn fun y hy => ?_
      apply hrect
      exact ⟨⟨by simp; linarith, by simp; exact hR.le⟩, by simpa using hy⟩
    have hint_axis : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-R) R :=
      (hcont_axis.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    have hdiff_bound : ∀ ε : ℝ, 0 < ε → ε < R →
        ‖(∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I))) -
          I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I))‖ ≤ (π + 2) * M * ε := by
      intro ε hε hεR
      have hsplit1 : (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) =
          (∫ y : ℝ in (-R)..(-ε), F ((y : ℂ) * I)) +
          (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I)) +
          (∫ y : ℝ in ε..R, F ((y : ℂ) * I)) := by
        have hint_a : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-R) (-ε) :=
          hint_axis.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
            (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
        have hint_b : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-ε) ε :=
          hint_axis.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
            (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
        have hint_c : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume ε R :=
          hint_axis.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)
            Set.right_mem_uIcc)
        have hint_ab : IntervalIntegrable (fun y : ℝ => F ((y : ℂ) * I)) volume (-R) ε :=
          hint_axis.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
            (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
        have h1 := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
        have h2 := intervalIntegral.integral_add_adjacent_intervals hint_ab hint_c
        rw [← h2, ← h1]
      have heq :
          (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I))) -
          I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) =
          (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (ε * Complex.exp ((θ : ℂ) * I))) * F (ε * Complex.exp ((θ : ℂ) * I))) -
          I * (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I)) := by
        rw [hsplit1]
        linear_combination h_eps ε hε hεR
      rw [heq]
      have hnorm1 : ‖∫ θ : ℝ in (-π / 2)..(π / 2),
          (I * (ε * Complex.exp ((θ : ℂ) * I))) * F (ε * Complex.exp ((θ : ℂ) * I))‖ ≤ M * ε * π := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ε)
          (a := -π / 2) (b := π / 2) (f := fun θ : ℝ =>
            (I * (ε * Complex.exp ((θ : ℂ) * I))) * F (ε * Complex.exp ((θ : ℂ) * I)))
          (fun θ hθ => by
            rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hε.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            have hmem : (ε : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
              refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
              · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                  Complex.exp_ofReal_mul_I_re]
                have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
                linarith [mul_nonneg hε.le hcos]
              · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                  Complex.exp_ofReal_mul_I_re]
                nlinarith [Real.cos_le_one θ]
              · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                  Complex.exp_ofReal_mul_I_im]
                nlinarith [Real.neg_one_le_sin θ]
              · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                  Complex.exp_ofReal_mul_I_im]
                nlinarith [Real.sin_le_one θ]
            have hFle := hM _ hmem
            nlinarith)
        calc _ ≤ M * ε * |π / 2 - -π / 2| := hb
          _ = M * ε * π := by
              rw [show π / 2 - -π / 2 = π by ring, abs_of_pos Real.pi_pos]
      have hnorm2 : ‖I * (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I))‖ ≤ 2 * M * ε := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
          (a := -ε) (b := ε) (f := fun y : ℝ => F ((y : ℂ) * I))
          (fun y hy => by
            rw [Set.uIoc_of_le (by linarith)] at hy
            refine hM _ ⟨⟨?_, ?_⟩, ?_⟩
            · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, zero_mul, sub_self]
              linarith
            · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, zero_mul, sub_self]
              exact hR.le
            · exact ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩)
        calc _ ≤ M * |ε - -ε| := hb
          _ = 2 * M * ε := by
              rw [show ε - -ε = 2 * ε by ring, abs_of_pos (by linarith)]
              ring
      calc _ ≤ ‖∫ θ : ℝ in (-π / 2)..(π / 2),
              (I * (ε * Complex.exp ((θ : ℂ) * I))) * F (ε * Complex.exp ((θ : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-ε)..ε, F ((y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ M * ε * π + 2 * M * ε := add_le_add hnorm1 hnorm2
        _ = (π + 2) * M * ε := by ring
    apply sub_eq_zero.mp
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra! hpos
    set c := ‖(∫ θ : ℝ in (-π / 2)..(π / 2),
        (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I))) -
      I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I))‖
    let ε := min (R / 2) (c / (2 * ((π + 2) * M + 1)))
    have hε_pos : 0 < ε := by
      refine lt_min (half_pos hR) (div_pos hpos ?_)
      have : 0 ≤ (π + 2) * M := mul_nonneg (by linarith [Real.pi_pos]) hM_nonneg
      linarith
    have hεR : ε < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    have hle := hdiff_bound ε hε_pos hεR
    have hε_le : ε ≤ c / (2 * ((π + 2) * M + 1)) := min_le_right _ _
    have hden_pos : 0 < 2 * ((π + 2) * M + 1) := by
      have : 0 ≤ (π + 2) * M := mul_nonneg (by linarith [Real.pi_pos]) hM_nonneg
      linarith
    have hlt : (π + 2) * M * ε < c := by
      calc (π + 2) * M * ε ≤ (π + 2) * M * (c / (2 * ((π + 2) * M + 1))) :=
            mul_le_mul_of_nonneg_left hε_le (mul_nonneg (by linarith [Real.pi_pos]) hM_nonneg)
        _ < ((π + 2) * M + 1) * (c / (2 * ((π + 2) * M + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hpos hden_pos)
        _ = c / 2 := by field_simp [hden_pos.ne']
        _ < c := half_lt_self hpos
    linarith
  -- Step 3: Combine `hsemi` and `hrect_left` and peel off `G 0 / z`
  have hF_eq :
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I))) =
      -(∫ x : ℝ in (-δ)..0, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + (R : ℂ) * I)) := by
    have h0 : I * (∫ y : ℝ in (-R)..R, F (((0 : ℝ) : ℂ) + (y : ℂ) * I)) =
        I * (∫ y : ℝ in (-R)..R, F ((y : ℂ) * I)) := by simp
    rw [h0] at hrect_left
    linear_combination hsemi + hrect_left
  -- Rewrite each integral of `F` as integral of `H_G` minus `G 0 * integral of (1/z)`
  have hH_cont : ContinuousOn H_G (U \ {0}) := by
    intro z ⟨hzU, hz0⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hG_at : ContinuousAt G z := (hG_diff.differentiableAt (hU_open.mem_nhds hzU)).continuousAt
    exact (hG_at.mul ((continuous_id.mul continuous_const).cexp.continuousAt)).mul
      ((continuousAt_const.div continuousAt_id hz0).add (continuousAt_id.div_const _))
  have hinv_cont : ContinuousOn (fun z : ℂ => G 0 / z) (U \ {0}) := fun z hz =>
    (continuousAt_const.div continuousAt_id hz.2).continuousWithinAt
  have hsemi_split :
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I))) =
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I))) -
      I * (π : ℂ) * G 0 := by
    have hcongr : ∀ θ ∈ Set.uIcc (-π / 2) (π / 2),
        (I * (R * Complex.exp ((θ : ℂ) * I))) * F (R * Complex.exp ((θ : ℂ) * I)) =
        (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I)) - I * G 0 := by
      intro θ _
      have hz0 : (R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
      rw [hF_of_ne _ hz0, mul_sub]
      congr 1
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hexp0 : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hR0, hexp0]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub]
    · simp only [intervalIntegral.integral_const, Complex.real_smul]
      have : (π / 2 - -π / 2 : ℝ) = π := by ring
      rw [this]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      refine (continuous_const.mul hmap).continuousOn.mul (hH_cont.comp hmap.continuousOn fun θ hθ => ?_)
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      refine ⟨hrect ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)⟩
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        linarith [mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)]
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        nlinarith [Real.cos_le_one θ]
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        nlinarith [Real.neg_one_le_sin θ]
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        nlinarith [Real.sin_le_one θ]
    · exact intervalIntegrable_const
  have hbot_split :
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
      (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      G 0 * (∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
    have hne : ∀ x : ℝ, (x : ℂ) + ((-R : ℝ) : ℂ) * I ≠ 0 := fun x h => by
      have := congrArg Complex.im h; simp [hR.ne'] at this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hF_of_ne _ (hne x), mul_one_div]
    · refine ContinuousOn.intervalIntegrable ?_
      refine hH_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩,
        ⟨by simp, by simp; linarith⟩⟩, hne x⟩
    · refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      intro x _
      exact (continuousAt_const.div (Complex.continuous_ofReal.add continuous_const).continuousAt
        (hne x)).continuousWithinAt
  have htop_split :
      (∫ x : ℝ in (-δ)..0, F ((x : ℂ) + (R : ℂ) * I)) =
      (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)) -
      G 0 * (∫ x : ℝ in (-δ)..0, (1 : ℂ) / ((x : ℂ) + (R : ℂ) * I)) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (R : ℂ) * I ≠ 0 := fun x h => by
      have := congrArg Complex.im h; simp [hR.ne'] at this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hF_of_ne _ (hne x), mul_one_div]
    · refine ContinuousOn.intervalIntegrable ?_
      refine hH_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩,
        ⟨by simp; linarith, by simp⟩⟩, hne x⟩
    · refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      intro x _
      exact (continuousAt_const.div (Complex.continuous_ofReal.add continuous_const).continuousAt
        (hne x)).continuousWithinAt
  have hleft_split :
      (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) -
      G 0 * (∫ y : ℝ in (-R)..R, (1 : ℂ) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hne : ∀ y : ℝ, ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
      have := congrArg Complex.re h; simp [hδ.ne'] at this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      rw [hF_of_ne _ (hne y), mul_one_div]
    · refine ContinuousOn.intervalIntegrable ?_
      refine hH_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ⟨hrect ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, hne y⟩
    · refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      intro y _
      exact (continuousAt_const.div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        (hne y)).continuousWithinAt
  rw [hsemi_split, hbot_split, htop_split, hleft_split] at hF_eq
  have hinv := inv_left_rect_integral hR hδ
  linear_combination -hF_eq + G 0 * hinv

lemma circle_formula_laplaceTrunc {f : ℝ → ℝ} {B R T : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hT : 0 ≤ T)
    (hf_meas : Measurable f) (hf_bound : ∀ t ≥ 0, |f t| ≤ B) :
    let H_g : ℂ → ℂ := fun z => (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) * Complex.exp (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    (2 * (π : ℂ) * I) * (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ))) =
      (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))) +
      (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))) := by
  intro H_g
  let P : ℂ → ℂ := fun z => (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) * Complex.exp (z * (T : ℂ)) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hP_diff : Differentiable ℂ P :=
    ((differentiable_laplaceTrunc hB hf_meas hf_bound hT).mul
      ((differentiable_id.mul (differentiable_const (T : ℂ))).cexp)).mul
      ((differentiable_const 1).add ((differentiable_id.pow 2).div_const _))
  have hcauchy := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (c := 0) (f := P) hR Set.countable_empty hP_diff.continuous.continuousOn
    (fun z _ => hP_diff z)
  have hP0 : P 0 = (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ))) := by simp [P]
  rw [hP0] at hcauchy
  simp only [smul_eq_mul, sub_zero] at hcauchy
  -- Unfold `circleIntegral`
  let φ : ℝ → ℂ := fun θ => (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))
  have hcircle_eq : (∮ z in C(0, R), z⁻¹ * P z) = ∫ θ : ℝ in (0 : ℝ)..(2 * π), φ θ := by
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hz0 : (R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hmap : circleMap 0 R θ = (R : ℂ) * Complex.exp ((θ : ℂ) * I) := by simp [circleMap]
    have hderiv : deriv (circleMap 0 R) θ = (R : ℂ) * Complex.exp ((θ : ℂ) * I) * I := by
      simp [deriv_circleMap, circleMap]
    rw [smul_eq_mul, hderiv, hmap]
    simp only [P, φ, H_g]
    field_simp [hz0, Complex.ofReal_ne_zero.mpr hR.ne']
  have hφ_per : Function.Periodic φ (2 * π) := by
    intro θ
    simp only [φ]
    have hexp : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have : ((2 * π : ℝ) : ℂ) * I = 2 * (π : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hφ_cont : Continuous φ := by
    have hmap : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hmap_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := fun θ =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hg_cont : Continuous ((fun z : ℂ => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)))) :=
      (differentiable_laplaceTrunc hB hf_meas hf_bound hT).continuous
    refine (continuous_const.mul hmap).mul ?_
    exact ((hg_cont.comp hmap).mul
      (Complex.continuous_exp.comp (hmap.mul continuous_const))).mul
      ((continuous_const.div hmap hmap_ne).add (hmap.div_const _))
  have hshift : (∫ θ : ℝ in (0 : ℝ)..(2 * π), φ θ) = ∫ θ : ℝ in (-π / 2)..(3 * π / 2), φ θ := by
    have h := hφ_per.intervalIntegral_add_eq (-π / 2) 0
    simpa [show -π / 2 + 2 * π = 3 * π / 2 by ring] using h.symm
  have hsplit : (∫ θ : ℝ in (-π / 2)..(3 * π / 2), φ θ) =
      (∫ θ : ℝ in (-π / 2)..(π / 2), φ θ) + (∫ θ : ℝ in (π / 2)..(3 * π / 2), φ θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable _ _) (hφ_cont.intervalIntegrable _ _)).symm
  rw [← hcauchy, hcircle_eq, hshift, hsplit]

lemma newman_tauberian
    {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable f)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG_diff : DifferentiableOn ℂ G U)
    (hG_lap : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ)))) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose `R > 0` so that `2 * B / R < η / 2`
  let R : ℝ := 4 * B / η + 1
  have hR : 0 < R := by positivity
  have hBR : 2 * B / R < η / 2 := by
    rw [div_lt_iff₀ hR]
    have h1 : 4 * B / η < R := by simp [R]
    have : 2 * B = (η / 2) * (4 * B / η) := by field_simp [hη.ne']; ring
    rw [this]
    exact mul_lt_mul_of_pos_left h1 (half_pos hη)
  -- Choose `δ > 0` such that `[-δ, R] × [-R, R] ⊆ U`
  obtain ⟨δ, hδ, hrect⟩ := exists_delta_rect_subset hU_open hU_sub hR
  -- Uniform bound `M` on `G(z) * (1/z + z/R^2)` along the three segments of `L_rect`
  let K_base : ℂ → ℂ := fun z => G z * (1 / z + z / (R : ℂ) ^ 2)
  have hK_cont : ContinuousOn K_base (U \ {0}) := by
    intro z ⟨hzU, hz0⟩
    exact ((hG_diff.differentiableAt (hU_open.mem_nhds hzU)).continuousAt.mul
      ((continuousAt_const.div continuousAt_id hz0).add (continuousAt_id.div_const _))).continuousWithinAt
  have hbot_cont : ContinuousOn (fun x : ℝ => K_base ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) 0) := by
    refine hK_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx => ?_
    refine ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩, ⟨by simp, by simp; linarith⟩⟩, ?_⟩
    intro h; have := congrArg Complex.im h; simp [hR.ne'] at this
  have htop_cont : ContinuousOn (fun x : ℝ => K_base ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-δ) 0) := by
    refine hK_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x hx => ?_
    refine ⟨hrect ⟨⟨by simpa using hx.1, by simp; linarith [hx.2]⟩, ⟨by simp; linarith, by simp⟩⟩, ?_⟩
    intro h; have := congrArg Complex.im h; simp [hR.ne'] at this
  have hleft_cont : ContinuousOn (fun y : ℝ => K_base (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine hK_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun y hy => ?_
    refine ⟨hrect ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
    intro h; have := congrArg Complex.re h; simp [hδ.ne'] at this
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hbot_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn htop_cont
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hleft_cont
  let M : ℝ := max 1 (max M₁ (max M₂ M₃))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM₁_le : ∀ x ∈ Set.Icc (-δ) 0, ‖K_base ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ M := fun x hx =>
    (hM₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM₂_le : ∀ x ∈ Set.Icc (-δ) 0, ‖K_base ((x : ℂ) + (R : ℂ) * I)‖ ≤ M := fun x hx =>
    (hM₂ x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hM₃_le : ∀ y ∈ Set.Icc (-R) R, ‖K_base (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M := fun y hy =>
    (hM₃ y hy).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  -- Main estimate for any `T > 0`
  have hmain : ∀ T : ℝ, 0 < T →
      ‖G 0 - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ)))‖ ≤ 2 * B / R + (M / π) * (R * Real.exp (-δ * T) + 1 / T) := by
    intro T hT
    let H_G : ℂ → ℂ := fun z => G z * Complex.exp (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    let H_g : ℂ → ℂ := fun z => (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) * Complex.exp (z * (T : ℂ)) * (1 / z + z / (R : ℂ) ^ 2)
    have hG_eq := contour_formula_G (T := T) hR hδ hU_open hrect hG_diff
    have hg_eq := circle_formula_laplaceTrunc hB hR hT.le hf_meas hf_bound
    have hsub_eq :
        (2 * (π : ℂ) * I) * (G 0 - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ)))) =
        ((∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I)))) -
        (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))) -
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))) := by
      linear_combination hG_eq - hg_eq
    -- Bound Term 1: right semicircle `θ ∈ [-π/2, π/2]`
    have hterm1 :
        ‖(∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I)))‖ ≤
        2 * π * B / R := by
      have hmap : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hmap_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := fun θ =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
      have hG_int : IntervalIntegrable
          (fun θ : ℝ => (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I)))
          volume (-π / 2) (π / 2) := by
        refine ContinuousOn.intervalIntegrable ?_
        have hH_cont : ContinuousOn H_G (U \ {0}) := fun z ⟨hzU, hz0⟩ =>
          (((hG_diff.differentiableAt (hU_open.mem_nhds hzU)).continuousAt.mul
            ((continuous_id.mul continuous_const).cexp.continuousAt)).mul
            ((continuousAt_const.div continuousAt_id hz0).add (continuousAt_id.div_const _))).continuousWithinAt
        refine (continuous_const.mul hmap).continuousOn.mul (hH_cont.comp hmap.continuousOn fun θ hθ => ?_)
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        refine ⟨hrect ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hmap_ne θ⟩
        · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]
          linarith [mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)]
        · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]
          nlinarith [Real.cos_le_one θ]
        · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im]
          nlinarith [Real.neg_one_le_sin θ]
        · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im]
          nlinarith [Real.sin_le_one θ]
      have hg_int : IntervalIntegrable
          (fun θ : ℝ => (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I)))
          volume (-π / 2) (π / 2) := by
        have hcont : Continuous
            (fun θ : ℝ => (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))) :=
          (continuous_const.mul hmap).mul
            ((((differentiable_laplaceTrunc hB hf_meas hf_bound hT.le).continuous.comp hmap).mul
              (Complex.continuous_exp.comp (hmap.mul continuous_const))).mul
              ((continuous_const.div hmap hmap_ne).add (hmap.div_const _)))
        exact hcont.intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hG_int hg_int]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R)
        (a := -π / 2) (b := π / 2)
        (f := fun θ : ℝ =>
          (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I)) -
          (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I)))
        (fun θ hθ => ?_)
      · calc _ ≤ (2 * B / R) * |π / 2 - -π / 2| := hb
          _ = 2 * π * B / R := by
              rw [show π / 2 - -π / 2 = π by ring, abs_of_pos Real.pi_pos]
              ring
      · rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
        have hfact :
            (I * z) * H_G z - (I * z) * H_g z =
            (G z - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)))) * Complex.exp (z * (T : ℂ)) *
              ((I * z) * (1 / z + z / (R : ℂ) ^ 2)) := by
          simp only [H_G, H_g]; ring
        rw [hfact, norm_mul, norm_mul, norm_circle_kernel R θ hR]
        rcases eq_or_lt_of_le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩) with hcos0 | hcos_pos
        · rw [← hcos0, abs_zero, mul_zero, mul_zero]
          positivity
        · have hz_re : z.re = R * Real.cos θ := by
            simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
          have hz_re_pos : 0 < z.re := by rw [hz_re]; positivity
          have htail : G z - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) =
              ∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
            rw [hG_lap z hz_re_pos, intervalIntegral.integral_of_le hT.le]
            have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
              ext t
              simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
              constructor
              · intro ht
                rcases le_or_gt t T with hle | hgt
                · exact Or.inl ⟨ht, hle⟩
                · exact Or.inr hgt
              · rintro (⟨ht, _⟩ | ht)
                · exact ht
                · exact hT.trans ht
            have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) :=
              Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
            have hint_all : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ)))
                (Set.Ioi (0 : ℝ)) volume := by
              have hmeas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ)))
                  (volume.restrict (Set.Ioi (0 : ℝ))) :=
                ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
                  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
              have hdom : IntegrableOn (fun t : ℝ => B * Real.exp ((-z.re) * t)) (Set.Ioi (0 : ℝ)) volume :=
                (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz_re_pos) 0).const_mul B
              refine hdom.mono' hmeas ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
              have hre : (-z * (t : ℂ)).re = (-z.re) * t := by simp
              rw [hre]
              exact mul_le_mul_of_nonneg_right (hf_bound t ht.le) (Real.exp_nonneg _)
            rw [hunion, setIntegral_union hdisj measurableSet_Ioi
              (hint_all.mono_set (by rw [hunion]; exact Set.subset_union_left))
              (hint_all.mono_set (by rw [hunion]; exact Set.subset_union_right)),
              add_sub_cancel_left]
          have htail_norm : ‖G z - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)))‖ ≤ B * Real.exp (-z.re * T) / z.re := by
            rw [htail]
            have hdom : IntegrableOn (fun t : ℝ => B * Real.exp ((-z.re) * t)) (Set.Ioi T) volume :=
              (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz_re_pos) T).const_mul B
            have hle : ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
                ∫ t in Set.Ioi T, B * Real.exp ((-z.re) * t) := by
              refine (norm_integral_le_integral_norm _).trans ?_
              refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun t ht => ?_
              · have hmeas : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ)))
                    (volume.restrict (Set.Ioi T)) :=
                  ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
                    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
                exact (hdom.mono' hmeas (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
                    have : (-z * (u : ℂ)).re = (-z.re) * u := by simp
                    rw [this]
                    exact mul_le_mul_of_nonneg_right (hf_bound u (hT.trans hu).le) (Real.exp_nonneg _))).norm
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
                have : (-z * (t : ℂ)).re = (-z.re) * t := by simp
                rw [this]
                exact mul_le_mul_of_nonneg_right (hf_bound t (hT.trans ht).le) (Real.exp_nonneg _)
            have hreal_int : ∫ t in Set.Ioi T, B * Real.exp ((-z.re) * t) =
                B * Real.exp (-z.re * T) / z.re := by
              rw [integral_const_mul]
              have h := congrArg Complex.re
                (integral_cexp_neg_mul_Ioi (z := (z.re : ℂ)) (by simpa using hz_re_pos) T)
              have hre_int : (∫ t in Set.Ioi T, Complex.exp (-(z.re : ℂ) * (t : ℂ))).re =
                  ∫ t in Set.Ioi T, Real.exp ((-z.re) * t) := by
                have hc := Complex.reCLM.integral_comp_comm
                  (integrableOn_cexp_neg_mul_Ioi (z := (z.re : ℂ)) (by simpa using hz_re_pos) T)
                have h1 : (∫ t in Set.Ioi T, Complex.reCLM (Complex.exp (-(z.re : ℂ) * (t : ℂ)))) =
                    ∫ t in Set.Ioi T, Real.exp ((-z.re) * t) := by
                  congr 1 with t
                  rw [Complex.reCLM_apply,
                    show -(z.re : ℂ) * (t : ℂ) = (((-z.re) * t : ℝ) : ℂ) by push_cast; ring,
                    ← Complex.ofReal_exp, Complex.ofReal_re]
                rw [← h1, hc, Complex.reCLM_apply]
              rw [hre_int] at h
              rw [h, show -(z.re : ℂ) * (T : ℂ) = (((-z.re) * T : ℝ) : ℂ) by push_cast; ring,
                ← Complex.ofReal_exp, ← Complex.ofReal_div, Complex.ofReal_re]
              ring
            exact hle.trans_eq hreal_int
          have hexp_norm : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (z.re * T) := by
            rw [Complex.norm_exp]; simp
          rw [hexp_norm, abs_of_pos hcos_pos]
          calc ‖G z - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)))‖ * Real.exp (z.re * T) * (2 * Real.cos θ)
              ≤ (B * Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T) * (2 * Real.cos θ) := by
                gcongr
            _ = 2 * B / R := by
                rw [hz_re]
                have hexp_cancel : Real.exp (-(R * Real.cos θ) * T) * Real.exp (R * Real.cos θ * T) = 1 := by
                  rw [← Real.exp_add]; simp
                have : (B * Real.exp (-(R * Real.cos θ) * T) / (R * Real.cos θ)) *
                    Real.exp (R * Real.cos θ * T) * (2 * Real.cos θ) =
                    (B * (Real.exp (-(R * Real.cos θ) * T) * Real.exp (R * Real.cos θ * T)) *
                      (2 * Real.cos θ)) / (R * Real.cos θ) := by ring
                rw [this, hexp_cancel, mul_one]
                field_simp [hR.ne', hcos_pos.ne']
    -- Bound Term 2: left semicircle `θ ∈ [π/2, 3π/2]`
    have hterm2 :
        ‖∫ θ : ℝ in (π / 2)..(3 * π / 2),
          (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))‖ ≤
        2 * π * B / R := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R)
        (a := π / 2) (b := 3 * π / 2)
        (f := fun θ : ℝ =>
          (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I)))
        (fun θ hθ => ?_)
      · calc _ ≤ (2 * B / R) * |3 * π / 2 - π / 2| := hb
          _ = 2 * π * B / R := by
              rw [show 3 * π / 2 - π / 2 = π by ring, abs_of_pos Real.pi_pos]
              ring
      · rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
        have hfact :
            (I * z) * H_g z =
            (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))) * Complex.exp (z * (T : ℂ)) *
              ((I * z) * (1 / z + z / (R : ℂ) ^ 2)) := by
          simp only [H_g]; ring
        rw [hfact, norm_mul, norm_mul, norm_circle_kernel R θ hR]
        have hcos_nonpos : Real.cos θ ≤ 0 := by
          have hθ' : θ - π ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have h := Real.cos_nonneg_of_mem_Icc hθ'
          rw [Real.cos_sub_pi] at h
          linarith
        rcases eq_or_lt_of_le hcos_nonpos with hcos0 | hcos_neg
        · rw [hcos0, abs_zero, mul_zero, mul_zero]
          positivity
        · have hz_re : z.re = R * Real.cos θ := by
            simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
          have hz_re_neg : z.re < 0 := by
            rw [hz_re]
            exact mul_neg_of_pos_of_neg hR hcos_neg
          have hpos_a : 0 < -z.re := neg_pos.mpr hz_re_neg
          have hg_norm : ‖(∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)))‖ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
            have hle : ‖∫ t : ℝ in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
                ∫ t : ℝ in (0 : ℝ)..T, B * Real.exp ((-z.re) * t) := by
              refine intervalIntegral.norm_integral_le_of_norm_le hT.le ?_ ?_
              · refine Filter.Eventually.of_forall fun t ht => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
                have : (-z * (t : ℂ)).re = (-z.re) * t := by simp
                rw [this]
                exact mul_le_mul_of_nonneg_right (hf_bound t ht.1.le) (Real.exp_nonneg _)
              · exact (continuous_const.mul (Real.continuous_exp.comp
                  (continuous_const.mul continuous_id))).intervalIntegrable _ _
            have hcalc : ∫ t : ℝ in (0 : ℝ)..T, B * Real.exp ((-z.re) * t) =
                B * (Real.exp ((-z.re) * T) - 1) / (-z.re) := by
              rw [intervalIntegral.integral_const_mul]
              have hftc : ∫ t : ℝ in (0 : ℝ)..T, Real.exp ((-z.re) * t) =
                  Real.exp ((-z.re) * T) / (-z.re) - Real.exp ((-z.re) * 0) / (-z.re) := by
                refine intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (f := fun x : ℝ => Real.exp ((-z.re) * x) / (-z.re)) (fun t _ => ?_) ?_
                · have h1 : HasDerivAt (fun x : ℝ => (-z.re) * x) (-z.re) t := by
                    simpa using (hasDerivAt_id t).const_mul (-z.re)
                  have h2 := (h1.exp).div_const (-z.re)
                  have heq : Real.exp ((-z.re) * t) * (-z.re) / (-z.re) = Real.exp ((-z.re) * t) :=
                    mul_div_cancel_right₀ _ hpos_a.ne'
                  exact heq ▸ h2
                · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
              rw [hftc, mul_zero, Real.exp_zero]
              ring
            rw [hcalc] at hle
            refine hle.trans ?_
            gcongr
            linarith
          have hexp_norm : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (z.re * T) := by
            rw [Complex.norm_exp]; simp
          rw [hexp_norm, abs_of_neg hcos_neg]
          calc ‖(∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)))‖ * Real.exp (z.re * T) * (2 * -Real.cos θ)
              ≤ (B * Real.exp (-z.re * T) / (-z.re)) * Real.exp (z.re * T) * (2 * -Real.cos θ) := by
                gcongr
                linarith
            _ = 2 * B / R := by
                rw [hz_re]
                have hexp_cancel : Real.exp (-(R * Real.cos θ) * T) * Real.exp (R * Real.cos θ * T) = 1 := by
                  rw [← Real.exp_add]; simp
                have : (B * Real.exp (-(R * Real.cos θ) * T) / -(R * Real.cos θ)) *
                    Real.exp (R * Real.cos θ * T) * (2 * -Real.cos θ) =
                    (B * (Real.exp (-(R * Real.cos θ) * T) * Real.exp (R * Real.cos θ * T)) *
                      (2 * -Real.cos θ)) / (R * -Real.cos θ) := by ring
                rw [this, hexp_cancel, mul_one]
                field_simp [hR.ne', hcos_neg.ne]
    -- Bound Term 3: left rectangle `L_rect`
    have hbot_norm : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ M / T := by
      have hle : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤
          ∫ x : ℝ in (-δ)..0, M * Real.exp (x * T) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
        · refine Filter.Eventually.of_forall fun x hx => ?_
          have hfact : H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
              K_base ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
                Complex.exp (((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (T : ℂ)) := by
            simp only [H_G, K_base]; ring
          rw [hfact, norm_mul, Complex.norm_exp]
          have hre : (((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (T : ℂ)).re = x * T := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hM₁_le x ⟨hx.1.le, hx.2⟩) (Real.exp_nonneg _)
        · exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_id.mul continuous_const))).intervalIntegrable _ _
      have hcalc : ∫ x : ℝ in (-δ)..0, M * Real.exp (x * T) = M * (1 - Real.exp (-δ * T)) / T := by
        rw [intervalIntegral.integral_const_mul]
        have hftc : ∫ x : ℝ in (-δ)..0, Real.exp (x * T) =
            Real.exp (0 * T) / T - Real.exp ((-δ) * T) / T := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ => Real.exp (u * T) / T) (fun x _ => ?_) ?_
          · have h1 : HasDerivAt (fun u : ℝ => u * T) T x := by
              simpa using (hasDerivAt_id x).mul_const T
            have h2 := (h1.exp).div_const T
            have heq : Real.exp (x * T) * T / T = Real.exp (x * T) := mul_div_cancel_right₀ _ hT.ne'
            exact heq ▸ h2
          · exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
        rw [hftc, zero_mul, Real.exp_zero]
        ring
      rw [hcalc] at hle
      refine hle.trans ?_
      have : 1 - Real.exp (-δ * T) ≤ 1 := by linarith [Real.exp_nonneg (-δ * T)]
      calc M * (1 - Real.exp (-δ * T)) / T ≤ M * 1 / T := by gcongr
        _ = M / T := by ring
    have htop_norm : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)‖ ≤ M / T := by
      have hle : ‖∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)‖ ≤
          ∫ x : ℝ in (-δ)..0, M * Real.exp (x * T) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
        · refine Filter.Eventually.of_forall fun x hx => ?_
          have hfact : H_G ((x : ℂ) + (R : ℂ) * I) =
              K_base ((x : ℂ) + (R : ℂ) * I) *
                Complex.exp (((x : ℂ) + (R : ℂ) * I) * (T : ℂ)) := by
            simp only [H_G, K_base]; ring
          rw [hfact, norm_mul, Complex.norm_exp]
          have hre : (((x : ℂ) + (R : ℂ) * I) * (T : ℂ)).re = x * T := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hM₂_le x ⟨hx.1.le, hx.2⟩) (Real.exp_nonneg _)
        · exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_id.mul continuous_const))).intervalIntegrable _ _
      have hcalc : ∫ x : ℝ in (-δ)..0, M * Real.exp (x * T) = M * (1 - Real.exp (-δ * T)) / T := by
        rw [intervalIntegral.integral_const_mul]
        have hftc : ∫ x : ℝ in (-δ)..0, Real.exp (x * T) =
            Real.exp (0 * T) / T - Real.exp ((-δ) * T) / T := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ => Real.exp (u * T) / T) (fun x _ => ?_) ?_
          · have h1 : HasDerivAt (fun u : ℝ => u * T) T x := by
              simpa using (hasDerivAt_id x).mul_const T
            have h2 := (h1.exp).div_const T
            have heq : Real.exp (x * T) * T / T = Real.exp (x * T) := mul_div_cancel_right₀ _ hT.ne'
            exact heq ▸ h2
          · exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
        rw [hftc, zero_mul, Real.exp_zero]
        ring
      rw [hcalc] at hle
      refine hle.trans ?_
      have : 1 - Real.exp (-δ * T) ≤ 1 := by linarith [Real.exp_nonneg (-δ * T)]
      calc M * (1 - Real.exp (-δ * T)) / T ≤ M * 1 / T := by gcongr
        _ = M / T := by ring
    have hleft_norm : ‖I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
        2 * R * M * Real.exp (-δ * T) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Real.exp (-δ * T))
        (a := -R) (b := R) (f := fun y : ℝ => H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy
          have hfact : H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
              K_base (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
                Complex.exp ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * (T : ℂ)) := by
            simp only [H_G, K_base]; ring
          rw [hfact, norm_mul, Complex.norm_exp]
          have hre : ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * (T : ℂ)).re = -δ * T := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hM₃_le y ⟨hy.1.le, hy.2⟩) (Real.exp_nonneg _))
      calc _ ≤ M * Real.exp (-δ * T) * |R - -R| := hb
        _ = 2 * R * M * Real.exp (-δ * T) := by
            rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
            ring
    have hterm3 :
        ‖-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))‖ ≤
        2 * R * M * Real.exp (-δ * T) + 2 * M / T := by
      have h1 := norm_add_le
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
        (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I))
      have h2 := norm_add_le
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))
        (I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
      rw [norm_neg] at h2
      have h2MT : M / T + M / T = 2 * M / T := by ring
      linarith
    have htotal : ‖(2 * (π : ℂ) * I) * (G 0 - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ))))‖ ≤
        4 * π * B / R + 2 * R * M * Real.exp (-δ * T) + 2 * M / T := by
      rw [hsub_eq]
      have h1 := norm_sub_le
        (((∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I)))) -
        (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))))
        (-(∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, H_G (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) +
          (∫ x : ℝ in (-δ)..0, H_G ((x : ℂ) + (R : ℂ) * I)))
      have h2 := norm_sub_le
        ((∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_G (R * Complex.exp ((θ : ℂ) * I))) -
         (∫ θ : ℝ in (-π / 2)..(π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I))))
        (∫ θ : ℝ in (π / 2)..(3 * π / 2), (I * (R * Complex.exp ((θ : ℂ) * I))) * H_g (R * Complex.exp ((θ : ℂ) * I)))
      have h4pi : 2 * π * B / R + 2 * π * B / R = 4 * π * B / R := by ring
      linarith
    have hnorm_lhs : ‖(2 * (π : ℂ) * I) * (G 0 - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ))))‖ =
        (2 * π) * ‖G 0 - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ)))‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [hnorm_lhs] at htotal
    have h2pi : 0 < 2 * π := by positivity
    rw [← le_div_iff₀' h2pi] at htotal
    refine htotal.trans_eq ?_
    field_simp [Real.pi_pos.ne']
    ring
  -- Now choose `T₀` large enough that `(M / π) * (R * exp(-δ * T) + 1 / T) < η / 2`
  have htail_tend : Tendsto (fun T : ℝ => (M / π) * (R * Real.exp (-δ * T) + 1 / T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => R * Real.exp (-δ * T)) atTop (𝓝 0) := by
      have hexp := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id)
      simpa using hexp.const_mul R
    have h2 : Tendsto (fun T : ℝ => (1 : ℝ) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h1.add h2).const_mul (M / π)
  have hev := (tendsto_order.mp htail_tend).2 (η / 2) (half_pos hη)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨max 1 T₁, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos ((le_max_left 1 T₁).trans hT)
  have hT_ge : T₁ ≤ T := (le_max_right 1 T₁).trans hT
  rw [dist_comm, dist_eq_norm]
  calc ‖G 0 - (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-(0 : ℂ) * (t : ℂ)))‖
      ≤ 2 * B / R + (M / π) * (R * Real.exp (-δ * T) + 1 / T) := hmain T hT_pos
    _ < η / 2 + η / 2 := add_lt_add hBR (hT₁ T hT_ge)
    _ = η := add_halves η

/- Part 5: From convergence of `∫_0^T (e^{-t} ψ(e^t) - 1) dt` to `ψ(N) ≤ (1 + ε) * N` -/

lemma exists_limit_integral_psi_sub_one :
    ∃ L : ℝ, Tendsto
      (fun T : ℝ => ∫ t in (0 : ℝ)..T, (Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1))
      atTop (𝓝 L) := by
  have hB : (0 : ℝ) < Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  let G0 : ℂ := (-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) ((0 : ℂ) + 1) /
      DirichletCharacter.LFunctionTrivChar₁ 1 ((0 : ℂ) + 1) - 1) / ((0 : ℂ) + 1)
  have htend_c := newman_tauberian hB f_psi_measurable (fun _ _ => f_psi_abs_le)
      isOpen_zeta_dom re_nonneg_subset_zeta_dom differentiableOn_zeta_G (fun _ hz => zeta_G_eq_laplace hz)
  refine ⟨G0.re, ?_⟩
  have hre := (Complex.continuous_re.tendsto G0).comp htend_c
  refine hre.congr fun T => ?_
  simp only [Function.comp_apply, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]

lemma intervalIntegrable_f_psi (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1) volume a b := by
  have hmono : Monotone (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
    Chebyshev.psi_mono.comp Real.exp_monotone
  have h1 : IntervalIntegrable (fun t : ℝ => Chebyshev.psi (Real.exp t)) volume a b :=
    hmono.intervalIntegrable
  have h2 : Continuous (fun t : ℝ => Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  have hprod : IntervalIntegrable (fun t : ℝ => Real.exp (-t) * Chebyshev.psi (Real.exp t)) volume a b := by
    simpa only [mul_comm] using h1.continuousOn_mul h2.continuousOn
  exact hprod.sub intervalIntegrable_const

lemma psi_eventually_le_real {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1 + ε) * x := by
  obtain ⟨L, htend⟩ := exists_limit_integral_psi_sub_one
  let δ : ℝ := Real.log (1 + ε / 2)
  have hδ_pos : 0 < δ := Real.log_pos (by linarith)
  have hexp_δ : Real.exp δ = 1 + ε / 2 := Real.exp_log (by linarith)
  let c : ℝ := (1 + ε) / (1 + ε / 2) - 1
  have hc_pos : 0 < c := by
    have hden : 0 < 1 + ε / 2 := by linarith
    rw [sub_pos, one_lt_div hden]
    linarith
  have hcδ : 0 < c * δ / 2 := by positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T₀, hT₀⟩ := htend (c * δ / 2) hcδ
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp T₀))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hx_T0 : T₀ ≤ Real.log x := by
    have hexp_le : Real.exp T₀ ≤ x := (le_max_right _ _).trans hx
    calc T₀ = Real.log (Real.exp T₀) := (Real.log_exp T₀).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos T₀) hexp_le
  by_contra! hgt
  let T : ℝ := Real.log x
  have hexp_T : Real.exp T = x := Real.exp_log hx_pos
  let f : ℝ → ℝ := fun t => Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1
  have hint_upper : (∫ t in T..(T + δ), f t) < c * δ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_f_psi 0 T) (intervalIntegrable_f_psi T (T + δ))
    have hdiff : ∫ t in T..(T + δ), f t = (∫ t in (0 : ℝ)..(T + δ), f t) - (∫ t in (0 : ℝ)..T, f t) := by
      linarith
    rw [hdiff]
    have h1 := hT₀ (T + δ) (by linarith)
    have h2 := hT₀ T hx_T0
    rw [Real.dist_eq] at h1 h2
    have h3 : (∫ t in (0 : ℝ)..(T + δ), f t) - (∫ t in (0 : ℝ)..T, f t) ≤
        |(∫ t in (0 : ℝ)..(T + δ), f t) - L| + |(∫ t in (0 : ℝ)..T, f t) - L| := by
      linarith [le_abs_self ((∫ t in (0 : ℝ)..(T + δ), f t) - L),
        neg_le_abs ((∫ t in (0 : ℝ)..T, f t) - L)]
    linarith
  have hint_lower : c * δ ≤ ∫ t in T..(T + δ), f t := by
    have hconst : ∫ _ in T..(T + δ), c = c * δ := by simp [smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_f_psi T (T + δ)) fun t ht => ?_
    have hexp_ge : x ≤ Real.exp t := by rw [← hexp_T]; exact Real.exp_le_exp.mpr ht.1
    have hexp_le : Real.exp t ≤ x * (1 + ε / 2) := by
      calc Real.exp t ≤ Real.exp (T + δ) := Real.exp_le_exp.mpr ht.2
        _ = Real.exp T * Real.exp δ := Real.exp_add T δ
        _ = x * (1 + ε / 2) := by rw [hexp_T, hexp_δ]
    have hpsi_ge : (1 + ε) * x ≤ Chebyshev.psi (Real.exp t) :=
      hgt.le.trans (Chebyshev.psi_mono hexp_ge)
    dsimp only [f]
    rw [Real.exp_neg, inv_mul_eq_div]
    have h1 : (1 + ε) / (1 + ε / 2) = ((1 + ε) * x) / (x * (1 + ε / 2)) := by
      field_simp [hx_pos.ne']
    have h2 : ((1 + ε) * x) / (x * (1 + ε / 2)) ≤ Chebyshev.psi (Real.exp t) / Real.exp t := by
      calc ((1 + ε) * x) / (x * (1 + ε / 2))
          ≤ ((1 + ε) * x) / Real.exp t :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos t) hexp_le
        _ ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
            div_le_div_of_nonneg_right hpsi_ge (Real.exp_nonneg t)
    linarith [h1, h2]
  linarith

lemma psi_eventually_ge_real {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ Chebyshev.psi x := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le_one : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨L, htend⟩ := exists_limit_integral_psi_sub_one
  have hhalf_lt : 0 < 1 - ε' / 2 := by linarith
  let δ : ℝ := -Real.log (1 - ε' / 2)
  have hδ_pos : 0 < δ := by
    have : Real.log (1 - ε' / 2) < 0 := Real.log_neg hhalf_lt (by linarith)
    linarith
  have hexp_neg_δ : Real.exp (-δ) = 1 - ε' / 2 := by
    simp [δ, Real.exp_log hhalf_lt]
  let c : ℝ := 1 - (1 - ε') / (1 - ε' / 2)
  have hc_pos : 0 < c := by
    have : (1 - ε') / (1 - ε' / 2) < 1 := by
      rw [div_lt_one hhalf_lt]
      linarith
    linarith
  have hcδ : 0 < c * δ / 2 := by positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T₀, hT₀⟩ := htend (c * δ / 2) hcδ
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp (T₀ + δ)))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hx_le : (1 - ε) * x ≤ (1 - ε') * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
  refine hx_le.trans ?_
  have hx_T0 : T₀ + δ ≤ Real.log x := by
    have hexp_le : Real.exp (T₀ + δ) ≤ x := (le_max_right _ _).trans hx
    calc T₀ + δ = Real.log (Real.exp (T₀ + δ)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hexp_le
  by_contra! hlt
  let T : ℝ := Real.log x
  have hexp_T : Real.exp T = x := Real.exp_log hx_pos
  let f : ℝ → ℝ := fun t => Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1
  have hint_lower : -(c * δ) < ∫ t in (T - δ)..T, f t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_f_psi 0 (T - δ)) (intervalIntegrable_f_psi (T - δ) T)
    have hdiff : ∫ t in (T - δ)..T, f t = (∫ t in (0 : ℝ)..T, f t) - (∫ t in (0 : ℝ)..(T - δ), f t) := by
      linarith
    rw [hdiff]
    have h1 := hT₀ T (by linarith)
    have h2 := hT₀ (T - δ) (by linarith)
    rw [Real.dist_eq] at h1 h2
    have h3 : -(|(∫ t in (0 : ℝ)..T, f t) - L| + |(∫ t in (0 : ℝ)..(T - δ), f t) - L|) ≤
        (∫ t in (0 : ℝ)..T, f t) - (∫ t in (0 : ℝ)..(T - δ), f t) := by
      linarith [neg_le_abs ((∫ t in (0 : ℝ)..T, f t) - L),
        le_abs_self ((∫ t in (0 : ℝ)..(T - δ), f t) - L)]
    linarith
  have hint_upper : (∫ t in (T - δ)..T, f t) ≤ -(c * δ) := by
    have hconst : ∫ _ in (T - δ)..T, (-c) = -(c * δ) := by simp [smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_f_psi (T - δ) T) intervalIntegrable_const fun t ht => ?_
    have hexp_le : Real.exp t ≤ x := by rw [← hexp_T]; exact Real.exp_le_exp.mpr ht.2
    have hexp_ge : x * (1 - ε' / 2) ≤ Real.exp t := by
      calc x * (1 - ε' / 2) = Real.exp T * Real.exp (-δ) := by rw [hexp_T, hexp_neg_δ]
        _ = Real.exp (T - δ) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
    have hpsi_le : Chebyshev.psi (Real.exp t) ≤ (1 - ε') * x :=
      (Chebyshev.psi_mono hexp_le).trans hlt.le
    dsimp only [f]
    rw [Real.exp_neg, inv_mul_eq_div]
    have h1 : (1 - ε') / (1 - ε' / 2) = ((1 - ε') * x) / (x * (1 - ε' / 2)) := by
      field_simp [hx_pos.ne']
    have h2 : Chebyshev.psi (Real.exp t) / Real.exp t ≤ ((1 - ε') * x) / (x * (1 - ε' / 2)) := by
      calc Chebyshev.psi (Real.exp t) / Real.exp t
          ≤ ((1 - ε') * x) / Real.exp t :=
            div_le_div_of_nonneg_right hpsi_le (Real.exp_nonneg t)
        _ ≤ ((1 - ε') * x) / (x * (1 - ε' / 2)) :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith) hx_pos.le)
              (mul_pos hx_pos hhalf_lt) hexp_ge
    linarith [h1, h2]
  linarith

lemma two_mul_sqrt_mul_log_le {η x : ℝ} (hη : 0 < η) (hx1 : 1 ≤ x) (hx2 : (8 / η) ^ 4 ≤ x) :
    2 * √x * Real.log x ≤ η * x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  let u : ℝ := √(√x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hu_sq : u ^ 2 = √x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu4 : u ^ 4 = x := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (√x) ^ 2 := by rw [hu_sq]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_u : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlog_x : Real.log x ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    push_cast
    linarith
  have hu_ge : 8 / η ≤ u := by
    by_contra! hlt
    have hpos8 : 0 ≤ 8 / η := by positivity
    have hpow : u ^ 4 < (8 / η) ^ 4 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    linarith [hu4]
  have h8 : 8 ≤ η * u := by rwa [div_le_iff₀ hη, mul_comm] at hu_ge
  calc 2 * √x * Real.log x
      ≤ 2 * √x * (4 * u) := by
        refine mul_le_mul_of_nonneg_left hlog_x (by positivity)
    _ = 8 * u ^ 3 := by rw [← hu_sq]; ring
    _ ≤ (η * u) * u ^ 3 := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = η * x := by rw [← hu4]; ring

lemma pnt_theta_and_psi_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ Chebyshev.theta x ∧ Chebyshev.psi x ≤ (1 + ε) * x := by
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [psi_eventually_ge_real hhalf, psi_eventually_le_real hε,
    eventually_ge_atTop (max 1 ((8 / (ε / 2)) ^ 4))] with x hge hle hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : (8 / (ε / 2)) ^ 4 ≤ x := (le_max_right _ _).trans hx
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
  have hsqrt := two_mul_sqrt_mul_log_le hhalf hx1 hx2
  have hpsi_sub : Chebyshev.psi x - Chebyshev.theta x ≤ (ε / 2) * x :=
    (le_abs_self _).trans (hdiff.trans hsqrt)
  refine ⟨?_, hle⟩
  linarith

lemma prime_log_sum_Ioc_eventually {a b η : ℝ} (ha : 0 ≤ a) (hab : a < b) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop,
      ((b - a) - η) * X ≤ ∑ p ∈ (Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  let ε : ℝ := η / (2 * (a + b + 1))
  have hε_pos : 0 < ε := by positivity
  have hev_b : ∀ᶠ X : ℝ in atTop, (1 - ε) * (b * X) ≤ Chebyshev.theta (b * X) := by
    have ht : Tendsto (fun X : ℝ => b * X) atTop atTop :=
      Tendsto.const_mul_atTop hb_pos tendsto_id
    exact ht.eventually ((pnt_theta_and_psi_eventually hε_pos).mono fun u hu => hu.1)
  have hev_a : ∀ᶠ X : ℝ in atTop, Chebyshev.theta (a * X) ≤ (1 + ε) * (a * X) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · refine Filter.Eventually.of_forall fun X => ?_
      simp [Chebyshev.theta]
    · have ht : Tendsto (fun X : ℝ => a * X) atTop atTop :=
        Tendsto.const_mul_atTop ha_pos tendsto_id
      exact ht.eventually ((pnt_theta_and_psi_eventually hε_pos).mono fun u hu =>
        (Chebyshev.theta_le_psi u).trans hu.2)
  filter_upwards [hev_b, hev_a, eventually_ge_atTop (1 : ℝ)] with X hbX haX hX1
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  have hab_floor : ⌊a * X⌋₊ ≤ ⌊b * X⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hab.le hX_pos.le)
  have hsplit : Chebyshev.theta (b * X) - Chebyshev.theta (a * X) =
      ∑ p ∈ (Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    simp only [Chebyshev.theta]
    have hunion : Finset.Ioc 0 ⌊b * X⌋₊ = Finset.Ioc 0 ⌊a * X⌋₊ ∪ Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊ :=
      (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab_floor).symm
    have hdisj : Disjoint (Finset.Ioc 0 ⌊a * X⌋₊) (Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊) :=
      Finset.Ioc_disjoint_Ioc_of_le (le_refl _)
    rw [hunion, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    ring
  rw [← hsplit]
  have hε_bound : ε * (a + b) ≤ η := by
    have h1 : a + b ≤ 2 * (a + b + 1) := by linarith
    calc ε * (a + b) = η * ((a + b) / (2 * (a + b + 1))) := by simp only [ε]; ring
      _ ≤ η * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hη.le
          rw [div_le_one (by positivity)]
          exact h1
      _ = η := mul_one η
  nlinarith

lemma unit_free_of_sum_lt_one {A : Finset ℕ} (hsum : (∑ n ∈ A, (1 : ℚ) / n) < 1) :
    ∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1 := by
  intro S hSA heq
  have hle : (∑ n ∈ S, (1 : ℚ) / n) ≤ ∑ n ∈ A, (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hSA fun n _ _ => by positivity
  linarith

lemma kovac_lower_bound_of_has_unit_subset {N : ℕ} {A S : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hSA : S ⊆ A)
    (hS : (∑ n ∈ S, (1 : ℚ) / n) = 1)
    (hAne : (∑ n ∈ A, (1 : ℚ) / n) ≠ 1) :
    (1 : ℝ) / (N : ℝ) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| := by
  have hdiff_ne : (A \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hAS : A ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have heq : A = S := Finset.Subset.antisymm hAS hSA
    exact hAne (heq ▸ hS)
  obtain ⟨m, hm⟩ := hdiff_ne
  have hmA : m ∈ A := (Finset.mem_sdiff.mp hm).1
  have hmIcc : 1 ≤ m ∧ m ≤ N := Finset.mem_Icc.mp (hA hmA)
  have hsplit : (∑ n ∈ A, (1 : ℚ) / n) = (∑ n ∈ S, (1 : ℚ) / n) + (∑ n ∈ A \ S, (1 : ℚ) / n) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hSA]
  have hsingle : (1 : ℚ) / (m : ℚ) ≤ ∑ n ∈ A \ S, (1 : ℚ) / n :=
    Finset.single_le_sum (f := fun n : ℕ => (1 : ℚ) / n) (fun n _ => by positivity) hm
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hmIcc.1
  have hN_ge : (m : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hmIcc.2
  have hinv_le : (1 : ℚ) / (N : ℚ) ≤ (1 : ℚ) / (m : ℚ) :=
    one_div_le_one_div_of_le hm_pos hN_ge
  have hq : (1 : ℚ) / (N : ℚ) ≤ (∑ n ∈ A, (1 : ℚ) / n) - 1 := by
    linarith [hsplit, hS, hsingle, hinv_le]
  have hr : (1 : ℝ) / (N : ℝ) ≤ ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ) - 1 := by
    have hr0 : (((1 : ℚ) / (N : ℚ) : ℚ) : ℝ) ≤ (((∑ n ∈ A, (1 : ℚ) / n) - 1 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq
    simpa using hr0
  have habs : ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ) - 1 ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  exact hr.trans habs

lemma base6_unit_prefix_sum (r : ℕ) :
    let B : Finset ℕ :=
      (Finset.range (r + 1)).image (fun j => 2 * 6 ^ j) ∪
      (Finset.range (r + 1)).image (fun j => 3 * 6 ^ j)
    (∀ n ∈ B, 1 ≤ n ∧ n ≤ 3 * 6 ^ r) ∧
      (∑ n ∈ B, (1 : ℚ) / n) = 1 - 1 / (6 : ℚ) ^ (r + 1) := by
  induction r with
  | zero =>
    dsimp only
    constructor
    · intro n hn
      fin_cases hn <;> decide
    · norm_num
  | succ r ih =>
    dsimp only at ih ⊢
    set B_old : Finset ℕ :=
      (Finset.range (r + 1)).image (fun j => 2 * 6 ^ j) ∪
      (Finset.range (r + 1)).image (fun j => 3 * 6 ^ j)
    set B_new : Finset ℕ :=
      (Finset.range (r + 2)).image (fun j => 2 * 6 ^ j) ∪
      (Finset.range (r + 2)).image (fun j => 3 * 6 ^ j)
    have hpow_pos : 1 ≤ 6 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    have hB_eq : B_new = insert (2 * 6 ^ (r + 1)) (insert (3 * 6 ^ (r + 1)) B_old) := by
      ext x
      simp only [B_new, B_old, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_insert, Nat.lt_succ_iff]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · rcases eq_or_lt_of_le hj with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl⟩))
        · rcases eq_or_lt_of_le hj with rfl | hlt
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      · rintro (rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Or.inl ⟨r + 1, le_rfl, rfl⟩
        · exact Or.inr ⟨r + 1, le_rfl, rfl⟩
        · exact Or.inl ⟨j, by omega, rfl⟩
        · exact Or.inr ⟨j, by omega, rfl⟩
    have h2_gt : 3 * 6 ^ r < 2 * 6 ^ (r + 1) := by
      rw [pow_succ]
      omega
    have hnot3 : 3 * 6 ^ (r + 1) ∉ B_old := by
      intro hm
      have hb := (ih.1 _ hm).2
      omega
    have hnot2 : 2 * 6 ^ (r + 1) ∉ insert (3 * 6 ^ (r + 1)) B_old := by
      rw [Finset.mem_insert]
      rintro (heq | hm)
      · omega
      · have hb := (ih.1 _ hm).2
        omega
    rw [hB_eq]
    constructor
    · intro n hn
      simp only [Finset.mem_insert] at hn
      rcases hn with rfl | rfl | hn_old
      · omega
      · omega
      · have hb := ih.1 n hn_old
        exact ⟨hb.1, hb.2.trans (by omega)⟩
    · rw [Finset.sum_insert hnot2, Finset.sum_insert hnot3, ih.2]
      have h6ne : (6 : ℚ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      rw [pow_succ (6 : ℚ) (r + 1)]
      field_simp [h6ne]
      ring

lemma exists_unit_free_lt_inv_nat {N : ℕ} (hN : 3 ≤ N) :
    ∃ A ⊆ Finset.Icc 1 N,
      (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) ∧
      |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| < (1 : ℝ) / (N : ℝ) := by
  by_cases hN6 : N ≤ 6
  · interval_cases N
    · refine ⟨{2, 3}, by decide, unit_free_of_sum_lt_one (by norm_num), ?_⟩
      norm_num
    · refine ⟨{2, 3}, by decide, unit_free_of_sum_lt_one (by norm_num), ?_⟩
      norm_num
    · refine ⟨{2, 3}, by decide, unit_free_of_sum_lt_one (by norm_num), ?_⟩
      norm_num
    · refine ⟨{2, 4, 5}, by decide, unit_free_of_sum_lt_one (by norm_num), ?_⟩
      norm_num
  · push_neg at hN6
    have hNm1 : 6 ≤ N - 1 := by omega
    let k : ℕ := Nat.log 6 (N - 1)
    have hk1 : 1 ≤ k := by
      have hlog6 : Nat.log 6 6 = 1 := by decide
      rw [← hlog6]
      exact Nat.log_mono_right hNm1
    let r : ℕ := k - 1
    have hrk : r + 1 = k := Nat.sub_add_cancel hk1
    have hpow_le : 6 ^ (r + 1) ≤ N - 1 := by
      rw [hrk]
      exact Nat.pow_log_le_self 6 (by omega)
    have hlt_pow : N - 1 < 6 ^ (r + 2) := by
      have : r + 2 = k + 1 := by omega
      rw [this]
      exact Nat.lt_pow_succ_log_self (by decide) (N - 1)
    have hN_ge_m : 6 ^ (r + 1) + 1 ≤ N := by omega
    have hN_le_pow : N ≤ 6 ^ (r + 2) := by omega
    obtain ⟨hB_bounds, hB_sum⟩ := base6_unit_prefix_sum r
    set B : Finset ℕ :=
      (Finset.range (r + 1)).image (fun j => 2 * 6 ^ j) ∪
      (Finset.range (r + 1)).image (fun j => 3 * 6 ^ j)
    set m : ℕ := 6 ^ (r + 1) + 1
    have hm_gt : 3 * 6 ^ r < m := by
      dsimp only [m]
      rw [pow_succ]
      omega
    have hm_notMem : m ∉ B := by
      intro hmB
      have hb := (hB_bounds m hmB).2
      omega
    have hA_sum : (∑ n ∈ insert m B, (1 : ℚ) / n) =
        1 - 1 / ((6 : ℚ) ^ (r + 1) * ((6 : ℚ) ^ (r + 1) + 1)) := by
      rw [Finset.sum_insert hm_notMem, hB_sum]
      have h6pos : (0 : ℚ) < (6 : ℚ) ^ (r + 1) := by positivity
      have hm_cast : ((m : ℕ) : ℚ) = (6 : ℚ) ^ (r + 1) + 1 := by dsimp only [m]; push_cast; ring
      rw [hm_cast]
      field_simp [h6pos.ne', (by positivity : (0 : ℚ) < (6 : ℚ) ^ (r + 1) + 1).ne']
      ring
    refine ⟨insert m B, ?_, ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_Icc]
      rcases Finset.mem_insert.mp hn with rfl | hnB
      · exact ⟨by omega, hN_ge_m⟩
      · exact ⟨(hB_bounds n hnB).1, (hB_bounds n hnB).2.trans (hm_gt.le.trans hN_ge_m)⟩
    · refine unit_free_of_sum_lt_one ?_
      rw [hA_sum]
      have : (0 : ℚ) < 1 / ((6 : ℚ) ^ (r + 1) * ((6 : ℚ) ^ (r + 1) + 1)) := by positivity
      linarith
    · rw [hA_sum]
      push_cast
      have hsub : (1 : ℝ) - (1 - 1 / ((6 : ℝ) ^ (r + 1) * ((6 : ℝ) ^ (r + 1) + 1))) =
          1 / ((6 : ℝ) ^ (r + 1) * ((6 : ℝ) ^ (r + 1) + 1)) := by ring
      rw [hsub, abs_of_pos (by positivity)]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN_lt_den : (N : ℝ) < (6 : ℝ) ^ (r + 1) * ((6 : ℝ) ^ (r + 1) + 1) := by
        have h1 : (N : ℝ) ≤ (6 : ℝ) ^ (r + 2) := by exact_mod_cast hN_le_pow
        have h6ge : (6 : ℝ) ≤ (6 : ℝ) ^ (r + 1) := by
          have : 6 ≤ 6 ^ (r + 1) := by
            calc 6 = 6 ^ 1 := by ring
              _ ≤ 6 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          exact_mod_cast this
        calc (N : ℝ) ≤ (6 : ℝ) ^ (r + 2) := h1
          _ = (6 : ℝ) ^ (r + 1) * 6 := by rw [pow_succ]
          _ < (6 : ℝ) ^ (r + 1) * ((6 : ℝ) ^ (r + 1) + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
      exact one_div_lt_one_div_of_lt hN_pos hN_lt_den

/-- Vjekoslav Kovač's Exact Global Equivalence (`17 Aug 2025`): for **every** `N : ℕ` and `B : ℝ`,
bounding all non-unit subset sums from `{1, ..., N}` below by `B` is equivalent to bounding all
unit-free subset sums (`∀ S ⊆ A, ∑_{n ∈ S} 1/n ≠ 1`) below by `B`. -/
lemma kovac_unit_free_min_iff (N : ℕ) (B : ℝ) :
    (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
      B ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ↔
    (∀ A ⊆ Finset.Icc 1 N, (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
      B ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) := by
  constructor
  · intro h A hA huf
    exact h A hA (huf A Finset.Subset.rfl)
  · intro huf A hA hne
    by_cases hunit : ∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1
    · exact huf A hA hunit
    · push_neg at hunit
      obtain ⟨S, hSA, hS1⟩ := hunit
      by_cases hN3 : 3 ≤ N
      · have hge := kovac_lower_bound_of_has_unit_subset hA hSA hS1 hne
        obtain ⟨A₀, hA₀, huf₀, hlt₀⟩ := exists_unit_free_lt_inv_nat hN3
        exact (huf A₀ hA₀ huf₀).trans (hlt₀.le.trans hge)
      · interval_cases N
        · have : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
          subst this
          have : S = ∅ := Finset.subset_empty.mp hSA
          subst this
          norm_num at hS1
        · have hsub1 : A ⊆ {1} := by simpa using hA
          rcases Finset.subset_singleton_iff.mp hsub1 with rfl | rfl
          · have : S = ∅ := Finset.subset_empty.mp hSA
            subst this
            norm_num at hS1
          · exfalso
            apply hne
            norm_num
        · have h2_mem : ({2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
          have h2_uf : ∀ T ⊆ ({2} : Finset ℕ), (∑ n ∈ T, (1 : ℚ) / n) ≠ 1 :=
            unit_free_of_sum_lt_one (by norm_num)
          have hB_le : B ≤ 1 / 2 := by
            have := huf {2} h2_mem h2_uf
            norm_num at this
            linarith
          have hA_val : (1 : ℝ) / 2 ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| :=
            kovac_lower_bound_of_has_unit_subset hA hSA hS1 hne
          exact hB_le.trans hA_val

/- ### Mehtaab Sawhney's Subexponential Distinct-Sums Bound (`|Σ(N)| = e^{o(N)}`) -/

lemma prime_card_upto_le {N : ℕ} (hN : 4 ≤ N) :
    ((((Finset.Icc 1 N).filter Nat.Prime).card : ℕ) : ℝ) ≤
      Real.sqrt (N : ℝ) + 12 * (N : ℝ) / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set S : ℕ := Nat.sqrt N
  set P := (Finset.Icc 1 N).filter Nat.Prime
  set P_lo := P.filter (fun p => p ≤ S)
  set P_hi := P.filter (fun p => ¬ (p ≤ S))
  have hcard_eq : P.card = P_lo.card + P_hi.card := by
    have hunion : P = P_lo ∪ P_hi := by
      ext p
      simp only [P_lo, P_hi, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint P_lo P_hi := by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlo_sub : P_lo ⊆ Finset.Icc 1 S := by
    intro p hp
    simp only [P_lo, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1.1.1, hp.2⟩
  have hlo_le : (P_lo.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : P_lo.card ≤ S := (Finset.card_le_card hlo_sub).trans (by simp)
    have h2 : (S : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg S) hN_pos.le]
      have hsq : S ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
      exact_mod_cast hsq
    exact (Nat.cast_le.mpr h1).trans h2
  have hhi_log : (P_hi.card : ℝ) * (Real.log (N : ℝ) / 2) ≤ Chebyshev.theta (N : ℝ) := by
    have hsub_theta : P_hi ⊆ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [P_hi, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩
    calc (P_hi.card : ℝ) * (Real.log (N : ℝ) / 2)
        = ∑ _ ∈ P_hi, (Real.log (N : ℝ) / 2) := by simp
      _ ≤ ∑ p ∈ P_hi, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [P_hi, Finset.mem_filter, not_le] at hp
          have hp_sq : N < p * p := by
            have := Nat.lt_succ_sqrt N
            have hps : S + 1 ≤ p := hp.2
            nlinarith
          have hp_pos : (0 : ℝ) < (p : ℝ) := by
            simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
            exact Nat.cast_pos.mpr hp.1.1.1
          have hlog2 : Real.log (N : ℝ) ≤ 2 * Real.log (p : ℝ) := by
            have hle_cast : (N : ℝ) ≤ (p : ℝ) ^ 2 := by
              have hle_nat : N ≤ p ^ 2 := by rw [sq]; exact hp_sq.le
              exact_mod_cast hle_nat
            calc Real.log (N : ℝ) ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log hN_pos hle_cast
              _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; push_cast; ring
          linarith
      _ ≤ ∑ p ∈ (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_theta fun p hmem _ =>
            Real.log_nonneg (by
              have hm := Finset.mem_filter.mp hmem
              exact_mod_cast hm.2.one_lt.le)
      _ = Chebyshev.theta (N : ℝ) := rfl
  have htheta_le : Chebyshev.theta (N : ℝ) ≤ 6 * (N : ℝ) := by
    have hpsi := (Chebyshev.theta_le_psi (N : ℝ)).trans (Chebyshev.psi_le_const_mul_self hN_pos.le)
    have hlog4 : Real.log 4 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    nlinarith
  have hhi_le : (P_hi.card : ℝ) ≤ 12 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    linarith [hhi_log, htheta_le]
  rw [hcard_eq, Nat.cast_add]
  linarith

lemma smooth_elem_dvd_lcm_prod {N K n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ N / K) :
    n ∣ Nat.lcmUpto (N / K) * (Nat.lcmUpto (Nat.sqrt N)) ^ (Nat.log 2 N) := by
  have hn_ne : n ≠ 0 := by omega
  have hD_pos : 0 < Nat.lcmUpto (N / K) * (Nat.lcmUpto (Nat.sqrt N)) ^ (Nat.log 2 N) :=
    mul_pos (Nat.lcmUpto_pos _) (pow_pos (Nat.lcmUpto_pos _) _)
  rw [← Nat.factorization_le_iff_dvd hn_ne hD_pos.ne']
  intro p
  by_cases hp : p.Prime
  · rcases eq_or_lt_of_le (Nat.zero_le (n.factorization p)) with ha0 | ha_pos
    · rw [← ha0]; exact Nat.zero_le _
    · have hp_dvd : p ∣ n := (hp.dvd_iff_one_le_factorization hn_ne).mpr ha_pos
      have hp_le_NK : p ≤ N / K := hsm p hp hp_dvd
      have hpow_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hpow_le : p ^ (n.factorization p) ≤ N := (Nat.le_of_dvd hn1 hpow_dvd).trans hnN
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha_pos) with ha1 | ha2
      · have hp_lcm : p ∣ Nat.lcmUpto (N / K) := by
          have hp_mem : p ∈ Finset.Icc 1 (N / K) := Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le_NK⟩
          simpa [Nat.lcmUpto] using (Finset.dvd_lcm hp_mem : id p ∣ (Finset.Icc 1 (N / K)).lcm id)
        have h1 : 1 ≤ (Nat.lcmUpto (N / K)).factorization p :=
          (hp.dvd_iff_one_le_factorization (Nat.lcmUpto_pos _).ne').mp hp_lcm
        rw [Nat.factorization_mul (Nat.lcmUpto_pos _).ne' (pow_pos (Nat.lcmUpto_pos _) _).ne',
          Finsupp.add_apply]
        omega
      · have hp_sq_le : p * p ≤ N := by
          calc p * p = p ^ 2 := (sq p).symm
            _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_right hp.pos ha2
            _ ≤ N := hpow_le
        have hp_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq_le
        have hp_lcmS : p ∣ Nat.lcmUpto (Nat.sqrt N) := by
          have hp_mem : p ∈ Finset.Icc 1 (Nat.sqrt N) := Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_sqrt⟩
          simpa [Nat.lcmUpto] using (Finset.dvd_lcm hp_mem : id p ∣ (Finset.Icc 1 (Nat.sqrt N)).lcm id)
        have h1S : 1 ≤ (Nat.lcmUpto (Nat.sqrt N)).factorization p :=
          (hp.dvd_iff_one_le_factorization (Nat.lcmUpto_pos _).ne').mp hp_lcmS
        have ha_log : n.factorization p ≤ Nat.log 2 N := by
          have h2pow : 2 ^ (n.factorization p) ≤ N :=
            (Nat.pow_le_pow_left hp.two_le _).trans hpow_le
          exact Nat.le_log_of_pow_le (by decide) h2pow
        rw [Nat.factorization_mul (Nat.lcmUpto_pos _).ne' (pow_pos (Nat.lcmUpto_pos _) _).ne',
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        nlinarith
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

/-- Mehtaab Sawhney's Subexponential Distinct-Sums Bound (`01 Jul 2025`): for every `η > 0` and all
sufficiently large `N`, the total number of distinct rational values of `∑_{n ∈ A} 1 / n` over
`A ⊆ {1, ..., N}` is at most `exp (η * N)`. -/
lemma sawhney_distinct_sums_subexponential {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      ((((Finset.Icc 1 N).powerset.image
        (fun A : Finset ℕ => ∑ n ∈ A, (1 : ℚ) / n)).card : ℕ) : ℝ) ≤ Real.exp (η * (N : ℝ)) := by
  let K : ℕ := ⌈36 / η⌉₊ + 2
  have hK_pos : 0 < K := by positivity
  have h6K : 6 / (K : ℝ) ≤ η / 6 := by
    have hK_ge : 36 / η ≤ (K : ℝ) := by
      calc 36 / η ≤ (⌈36 / η⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith
    rw [div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have hmul : 36 ≤ (K : ℝ) * η := (div_le_iff₀ hη).mp hK_ge
    linarith
  let δ : ℝ := η / (24 * (K : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have h12δ_pos : 0 < 12 / δ := by positivity
  have hev_log : ∀ᶠ N : ℕ in atTop, (12 / δ + 24) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hev_log, eventually_ge_atTop (max 16 ⌈(64 / δ) ^ 4⌉₊)] with N hlogN hN_big
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN_big
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_ge24 : 24 ≤ Real.log (N : ℝ) := by linarith [hlogN, h12δ_pos]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_pow4 : (64 / δ) ^ 4 ≤ (N : ℝ) := by
    calc (64 / δ) ^ 4 ≤ (⌈(64 / δ) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hN_big)
  set sumQ : Finset ℕ → ℚ := fun A => ∑ n ∈ A, (1 : ℚ) / n
  set I := Finset.Icc 1 N
  set U_sm := I.filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ N / K)
  set U_rg := I.filter (fun n => ¬ (∀ p : ℕ, p.Prime → p ∣ n → p ≤ N / K))
  have hcard_prod : (I.powerset.image sumQ).card ≤
      (U_sm.powerset.image sumQ).card * (U_rg.powerset.image sumQ).card := by
    have hsub_img : I.powerset.image sumQ ⊆
        ((U_sm.powerset.image sumQ) ×ˢ (U_rg.powerset.image sumQ)).image (fun uv => uv.1 + uv.2) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨A, hA_pow, rfl⟩
      have hA_sub : A ⊆ I := Finset.mem_powerset.mp hA_pow
      refine Finset.mem_image.mpr ⟨(sumQ (A ∩ U_sm), sumQ (A ∩ U_rg)), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨A ∩ U_sm, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩,
          Finset.mem_image.mpr ⟨A ∩ U_rg, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩⟩
      · dsimp only [sumQ]
        have hdisj : Disjoint (A ∩ U_sm) (A ∩ U_rg) := by
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
          exact h2 h1
        have hunion : (A ∩ U_sm) ∪ (A ∩ U_rg) = A := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, U_sm, U_rg, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            by_cases hc : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ N / K
            · exact Or.inl ⟨hx, hA_sub hx, hc⟩
            · exact Or.inr ⟨hx, hA_sub hx, hc⟩
        rw [← Finset.sum_union hdisj, hunion]
    exact (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hrg_card : U_rg.card ≤ K * ((Finset.Icc 1 N).filter Nat.Prime).card := by
    let P_all := (Finset.Icc 1 N).filter Nat.Prime
    have hsub_rg : U_rg ⊆ (Finset.Icc 1 K ×ˢ P_all).image (fun jp => jp.1 * jp.2) := by
      intro n hn
      simp only [U_rg, I, Finset.mem_filter, Finset.mem_Icc] at hn
      push_neg at hn
      obtain ⟨⟨hn1, hnN⟩, p, hp, hp_dvd, hp_gt⟩ := hn
      refine Finset.mem_image.mpr ⟨(n / p, p), ?_, Nat.div_mul_cancel hp_dvd⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd hn1 hp_dvd) hp.pos
      · have hkp : N < K * p := by
          have := Nat.lt_mul_div_succ N hK_pos
          have hp1 : N / K + 1 ≤ p := hp_gt
          nlinarith
        have hmul : (n / p) * p = n := Nat.div_mul_cancel hp_dvd
        nlinarith [hp.pos]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_of_dvd hn1 hp_dvd).trans hnN⟩, hp⟩
    calc U_rg.card ≤ ((Finset.Icc 1 K ×ˢ P_all).image (fun jp => jp.1 * jp.2)).card :=
          Finset.card_le_card hsub_rg
      _ ≤ (Finset.Icc 1 K ×ˢ P_all).card := Finset.card_image_le
      _ = K * P_all.card := by simp
  have hrg_img : (U_rg.powerset.image sumQ).card ≤ 2 ^ (K * ((Finset.Icc 1 N).filter Nat.Prime).card) := by
    calc (U_rg.powerset.image sumQ).card ≤ U_rg.powerset.card := Finset.card_image_le
      _ = 2 ^ U_rg.card := Finset.card_powerset U_rg
      _ ≤ 2 ^ (K * ((Finset.Icc 1 N).filter Nat.Prime).card) := Nat.pow_le_pow_right (by decide) hrg_card
  set D : ℕ := Nat.lcmUpto (N / K) * (Nat.lcmUpto (Nat.sqrt N)) ^ (Nat.log 2 N)
  have hD_pos : 0 < D := mul_pos (Nat.lcmUpto_pos _) (pow_pos (Nat.lcmUpto_pos _) _)
  have hsm_img : (U_sm.powerset.image sumQ).card ≤ N * D + 1 := by
    have hinj : Set.InjOn (fun q : ℚ => q * (D : ℚ)) (U_sm.powerset.image sumQ : Set ℚ) := by
      intro q1 _ q2 _ heq
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne') heq
    have hsub_D : (U_sm.powerset.image sumQ).image (fun q : ℚ => q * (D : ℚ)) ⊆
        (Finset.Icc 0 (N * D)).image (fun m : ℕ => (m : ℚ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨C, hC_pow, rfl⟩
      have hC_sub : C ⊆ U_sm := Finset.mem_powerset.mp hC_pow
      refine Finset.mem_image.mpr ⟨∑ n ∈ C, D / n, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
      · have hle1 : ∑ n ∈ C, D / n ≤ ∑ _ ∈ C, D :=
          Finset.sum_le_sum fun n _ => Nat.div_le_self D n
        have hC_card : C.card ≤ N := by
          have hCI : C ⊆ I := hC_sub.trans (Finset.filter_subset _ _)
          exact (Finset.card_le_card hCI).trans (by simp [I])
        calc ∑ n ∈ C, D / n ≤ ∑ _ ∈ C, D := hle1
          _ = C.card * D := by simp
          _ ≤ N * D := Nat.mul_le_mul_right D hC_card
      · dsimp only [sumQ]
        rw [Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_sm := Finset.mem_filter.mp (hC_sub hn)
        have hnI := Finset.mem_Icc.mp hn_sm.1
        have hdvd : n ∣ D := smooth_elem_dvd_lcm_prod hnI.1 hnI.2 hn_sm.2
        rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), one_div_mul_eq_div]
    calc (U_sm.powerset.image sumQ).card
        = ((U_sm.powerset.image sumQ).image (fun q : ℚ => q * (D : ℚ))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc 0 (N * D)).image (fun m : ℕ => (m : ℚ))).card := Finset.card_le_card hsub_D
      _ ≤ (Finset.Icc 0 (N * D)).card := Finset.card_image_le
      _ = N * D + 1 := by simp
  let u : ℝ := √(√(N : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hu_sq : u ^ 2 = √(N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (N : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (√(N : ℝ)) ^ 2 := by rw [hu_sq]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hu_ge : 64 / δ ≤ u := by
    by_contra! hlt
    have hpow : u ^ 4 < (64 / δ) ^ 4 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    linarith [hu4]
  have hlog_le_4u : Real.log (N : ℝ) ≤ 4 * u := by
    have hlu : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hpow_log : Real.log (N : ℝ) = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]
      push_cast
      ring
    linarith
  have hsqrt_log_le : 12 * √(N : ℝ) * Real.log (N : ℝ) ≤ δ * (N : ℝ) := by
    have h64 : 64 ≤ δ * u := by rwa [div_le_iff₀ hδ_pos, mul_comm] at hu_ge
    calc 12 * √(N : ℝ) * Real.log (N : ℝ)
        ≤ 12 * √(N : ℝ) * (4 * u) := mul_le_mul_of_nonneg_left hlog_le_4u (by positivity)
      _ = 48 * u ^ 3 := by rw [← hu_sq]; ring
      _ ≤ 64 * u ^ 3 := by
          refine mul_le_mul_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 64) (by positivity)
      _ ≤ (δ * u) * u ^ 3 := mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = δ * (N : ℝ) := by rw [← hu4]; ring
  have hsqrt_le : √(N : ℝ) ≤ δ * (N : ℝ) := by
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by linarith
    calc √(N : ℝ) ≤ 12 * √(N : ℝ) * 1 := by linarith [Real.sqrt_nonneg (N : ℝ)]
      _ ≤ 12 * √(N : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ ≤ δ * (N : ℝ) := hsqrt_log_le
  have hprime_le : ((((Finset.Icc 1 N).filter Nat.Prime).card : ℕ) : ℝ) ≤ 2 * δ * (N : ℝ) := by
    have hp := prime_card_upto_le (by omega : 4 ≤ N)
    have h12 : 12 * (N : ℝ) / Real.log (N : ℝ) ≤ δ * (N : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have : 12 ≤ δ * Real.log (N : ℝ) := by
        have h1 : 12 / δ ≤ Real.log (N : ℝ) := by linarith
        rwa [div_le_iff₀ hδ_pos, mul_comm] at h1
      nlinarith
    linarith
  have hlog_D : Real.log (D : ℝ) ≤ (6 / (K : ℝ) + 2 * δ) * (N : ℝ) := by
    have h1_pos : (0 : ℝ) < (Nat.lcmUpto (N / K) : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos _)
    have h2_pos : (0 : ℝ) < (Nat.lcmUpto (Nat.sqrt N) : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos _)
    have hlog4 : Real.log 4 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have hpsi_NK : Real.log (Nat.lcmUpto (N / K) : ℝ) ≤ (6 / (K : ℝ)) * (N : ℝ) := by
      rw [← Chebyshev.psi_eq_log_lcmUpto]
      have hnn : (0 : ℝ) ≤ ((N / K : ℕ) : ℝ) := Nat.cast_nonneg (N / K)
      have hpsi := Chebyshev.psi_le_const_mul_self hnn
      have hdiv : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / (K : ℝ) := Nat.cast_div_le
      have h6 : Chebyshev.psi ((N / K : ℕ) : ℝ) ≤ 6 * ((N / K : ℕ) : ℝ) := by
        nlinarith only [hpsi, hlog4, hnn]
      calc Chebyshev.psi ((N / K : ℕ) : ℝ) ≤ 6 * ((N / K : ℕ) : ℝ) := h6
        _ ≤ 6 * ((N : ℝ) / (K : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = (6 / (K : ℝ)) * (N : ℝ) := by ring
    have hpsi_S : Real.log (Nat.lcmUpto (Nat.sqrt N) : ℝ) ≤ 6 * √(N : ℝ) := by
      rw [← Chebyshev.psi_eq_log_lcmUpto]
      have hnnS : (0 : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) := Nat.cast_nonneg (Nat.sqrt N)
      have hpsi := Chebyshev.psi_le_const_mul_self hnnS
      have hS : ((Nat.sqrt N : ℕ) : ℝ) ≤ √(N : ℝ) := by
        rw [Real.le_sqrt hnnS hN_pos.le]
        have hsq : (Nat.sqrt N) ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
        exact_mod_cast hsq
      nlinarith only [hpsi, hlog4, hS, hnnS]
    have hlog2N : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hnnL : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpow : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
      have hlog_pow : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpow)
      rw [Real.log_pow] at hlog_pow
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      nlinarith only [hlog_pow, hlog2_ge, hnnL]
    dsimp only [D]
    push_cast
    rw [Real.log_mul h1_pos.ne' (pow_pos h2_pos _).ne', Real.log_pow]
    calc Real.log (Nat.lcmUpto (N / K) : ℝ) + (Nat.log 2 N : ℝ) * Real.log (Nat.lcmUpto (Nat.sqrt N) : ℝ)
        ≤ (6 / (K : ℝ)) * (N : ℝ) + (2 * Real.log (N : ℝ)) * (6 * √(N : ℝ)) := by
          refine add_le_add hpsi_NK (mul_le_mul hlog2N hpsi_S (Real.log_nonneg (by exact_mod_cast Nat.lcmUpto_pos _)) (by positivity))
      _ = (6 / (K : ℝ)) * (N : ℝ) + 12 * √(N : ℝ) * Real.log (N : ℝ) := by ring
      _ ≤ (6 / (K : ℝ)) * (N : ℝ) + 2 * δ * (N : ℝ) := by linarith [hsqrt_log_le, mul_pos hδ_pos hN_pos]
      _ = (6 / (K : ℝ) + 2 * δ) * (N : ℝ) := by ring
  have hND1 : ((N * D + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) * (D : ℝ) := by
    have h1 : 1 ≤ N * D := Nat.mul_pos (by omega) hD_pos
    push_cast
    have : (1 : ℝ) ≤ (N : ℝ) * (D : ℝ) := by exact_mod_cast h1
    linarith
  have hlog_2N : Real.log (2 * (N : ℝ)) ≤ 2 * δ * (N : ℝ) := by
    have hlog2 : Real.log (2 * (N : ℝ)) ≤ Real.log (N : ℝ) + Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hN_pos.ne']
      have : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
      linarith
    have hlog_le_d : Real.log (N : ℝ) ≤ δ * (N : ℝ) := by
      calc Real.log (N : ℝ) ≤ 12 * √(N : ℝ) * Real.log (N : ℝ) := by
            have h12s : (1 : ℝ) ≤ 12 * √(N : ℝ) := by
              have : (1 : ℝ) ≤ √(N : ℝ) := by rw [Real.le_sqrt zero_le_one hN_pos.le]; exact_mod_cast (by omega : 1 ≤ N)
              linarith
            nlinarith [hlog_pos]
        _ ≤ δ * (N : ℝ) := hsqrt_log_le
    linarith
  have hlog_rg : Real.log (((2 ^ (K * ((Finset.Icc 1 N).filter Nat.Prime).card) : ℕ) : ℝ)) ≤
      2 * (K : ℝ) * δ * (N : ℝ) := by
    push_cast
    rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast
    calc (K : ℝ) * (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) * Real.log 2
        ≤ (K : ℝ) * (2 * δ * (N : ℝ)) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hprime_le (Nat.cast_nonneg K)) hlog2
            (Real.log_nonneg (by norm_num)) (by positivity)
      _ = 2 * (K : ℝ) * δ * (N : ℝ) := by ring
  have htot_cast : (((I.powerset.image sumQ).card : ℕ) : ℝ) ≤
      (2 * (N : ℝ) * (D : ℝ)) * (((2 ^ (K * ((Finset.Icc 1 N).filter Nat.Prime).card) : ℕ) : ℝ)) := by
    have h1 : (((I.powerset.image sumQ).card : ℕ) : ℝ) ≤
        (((U_sm.powerset.image sumQ).card : ℕ) : ℝ) * (((U_rg.powerset.image sumQ).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_prod
    have h2 : (((U_sm.powerset.image sumQ).card : ℕ) : ℝ) ≤ 2 * (N : ℝ) * (D : ℝ) :=
      (Nat.cast_le.mpr hsm_img).trans hND1
    have h3 : (((U_rg.powerset.image sumQ).card : ℕ) : ℝ) ≤
        (((2 ^ (K * ((Finset.Icc 1 N).filter Nat.Prime).card) : ℕ) : ℝ)) :=
      Nat.cast_le.mpr hrg_img
    exact h1.trans (mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity))
  have htot_exp : (2 * (N : ℝ) * (D : ℝ)) * (((2 ^ (K * ((Finset.Icc 1 N).filter Nat.Prime).card) : ℕ) : ℝ)) ≤
      Real.exp (η * (N : ℝ)) := by
    have h2ND_pos : 0 < 2 * (N : ℝ) * (D : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (((2 ^ (K * ((Finset.Icc 1 N).filter Nat.Prime).card) : ℕ) : ℝ)) := by positivity
    rw [← Real.log_le_iff_le_exp (mul_pos h2ND_pos hpow_pos),
      Real.log_mul h2ND_pos.ne' hpow_pos.ne',
      Real.log_mul (by positivity : (2 * (N : ℝ)) ≠ 0) (Nat.cast_pos.mpr hD_pos).ne']
    have hsum_coeff : 2 * δ + (6 / (K : ℝ) + 2 * δ) + 2 * (K : ℝ) * δ ≤ η := by
      have hd_bound : (4 + 2 * (K : ℝ)) * δ ≤ η / 2 := by
        dsimp only [δ]
        have h1 : 4 + 2 * (K : ℝ) ≤ (12 * (K : ℝ) + 1 / 2) := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          linarith
        calc (4 + 2 * (K : ℝ)) * (η / (24 * (K : ℝ) + 1))
            = η * ((4 + 2 * (K : ℝ)) / (24 * (K : ℝ) + 1)) := by ring
          _ ≤ η * (1 / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hη.le
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
          _ = η / 2 := by ring
      linarith [h6K, hd_bound]
    have hsum_N : (2 * δ + (6 / (K : ℝ) + 2 * δ) + 2 * (K : ℝ) * δ) * (N : ℝ) ≤ η * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hsum_coeff hN_pos.le
    linarith only [hlog_2N, hlog_D, hlog_rg, hsum_N]
  exact htot_cast.trans htot_exp

lemma exists_min_nonunit_subset (N : ℕ) :
    ∃ A₀ ⊆ Finset.Icc 1 N, (∑ n ∈ A₀, (1 : ℚ) / n) ≠ 1 ∧
      ∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        |1 - ((∑ n ∈ A₀, (1 : ℚ) / n : ℚ) : ℝ)| ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| := by
  let Cand := (Finset.Icc 1 N).powerset.filter (fun A : Finset ℕ => (∑ n ∈ A, (1 : ℚ) / n) ≠ 1)
  have hemp : (∅ : Finset ℕ) ∈ Cand := by simp [Cand]
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ :=
    Finset.exists_min_image Cand (fun A : Finset ℕ => |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ⟨∅, hemp⟩
  simp only [Cand, Finset.mem_filter, Finset.mem_powerset] at hA₀_mem hA₀_min
  exact ⟨A₀, hA₀_mem.1, hA₀_mem.2, fun A hA hne => hA₀_min A ⟨hA, hne⟩⟩

lemma den_dvd_of_mul_int {q : ℚ} {M : ℕ} {z : ℤ} (h : q * (M : ℚ) = (z : ℚ)) :
    q.den ∣ M := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := by
    have := q.num_div_den
    field_simp [hden_ne] at this ⊢
    linarith
  have hmul_q : (q.num : ℚ) * (M : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    calc (q.num : ℚ) * (M : ℚ) = (q * (q.den : ℚ)) * (M : ℚ) := by rw [hq_eq]
      _ = (q * (M : ℚ)) * (q.den : ℚ) := by ring
      _ = (z : ℚ) * (q.den : ℚ) := by rw [h]
  have hmul_z : q.num * (M : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_nat : q.num.natAbs * M = z.natAbs * q.den := by
    have h1 := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using h1
  have hdvd_prod : q.den ∣ q.num.natAbs * M := ⟨z.natAbs, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_prod

lemma abs_rat_ge_inv_den {q : ℚ} (hq : q ≠ 0) :
    (1 : ℝ) / (q.den : ℝ) ≤ |(q : ℝ)| := by
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnum_ge : (1 : ℝ) ≤ |(q.num : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |q.num| := Int.one_le_abs hnum_ne
    exact_mod_cast h1
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hcast, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right hnum_ge hden_pos.le

lemma prime_not_dvd_finset_lcm {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hnot : ∀ n ∈ S, ¬ (p ∣ n)) :
    ¬ (p ∣ S.lcm id) := by
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s _ ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hdvd_mul : p ∣ id a * s.lcm id := hdvd.trans (Nat.lcm_dvd_mul _ _)
    rcases hp.dvd_mul.mp hdvd_mul with hpa | hps
    · exact hnot a (Finset.mem_insert_self a s) hpa
    · exact ih (fun n hn => hnot n (Finset.mem_insert_of_mem hn)) hps

lemma prod_primes_dvd_of_forall_dvd {M : ℕ} (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ M) :
    (∏ p ∈ P, p) ∣ M := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not ih =>
    rw [Finset.prod_insert hp_not]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      rw [hp.coprime_iff_not_dvd]
      intro hpq
      have hq_prime : q.Prime := hprime q (Finset.mem_insert_of_mem hq)
      have heq : p = q := ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq).symm
      exact hp_not (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

lemma sub_sum_den_dvd_lcm {B₁ B₂ U : Finset ℕ}
    (hU_pos : ∀ n ∈ U, 1 ≤ n) (hB₁ : B₁ ⊆ U) (hB₂ : B₂ ⊆ U) :
    ((∑ n ∈ B₁, (1 : ℚ) / n) - (∑ n ∈ B₂, (1 : ℚ) / n)).den ∣ U.lcm id := by
  let M : ℕ := U.lcm id
  refine den_dvd_of_mul_int (z := ((∑ n ∈ B₁, M / n : ℕ) : ℤ) - ((∑ n ∈ B₂, M / n : ℕ) : ℤ)) ?_
  rw [sub_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum, Nat.cast_sum]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnU : n ∈ U := hB₁ hn
    have hdvd : n ∣ M := Finset.dvd_lcm hnU
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hU_pos n hnU; omega)
    rw [Nat.cast_div hdvd hn_ne, one_div_mul_eq_div]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnU : n ∈ U := hB₂ hn
    have hdvd : n ∣ M := Finset.dvd_lcm hnU
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hU_pos n hnU; omega)
    rw [Nat.cast_div hdvd hn_ne, one_div_mul_eq_div]

lemma den_sub_mul_prod_cancel_dvd_lcm {X : ℕ} {A₁ A₂ P_c : Finset ℕ}
    (hA₁ : A₁ ⊆ Finset.Icc 1 X) (hA₂ : A₂ ⊆ Finset.Icc 1 X)
    (hPc : P_c ⊆ (Finset.Icc 1 X).filter Nat.Prime)
    (hcancel : ∀ p ∈ P_c,
      (∑ n ∈ A₁.filter (fun n => p ∣ n), (1 : ℚ) / n) =
      (∑ n ∈ A₂.filter (fun n => p ∣ n), (1 : ℚ) / n)) :
    ((∑ n ∈ A₁, (1 : ℚ) / n) - (∑ n ∈ A₂, (1 : ℚ) / n)).den * (∏ p ∈ P_c, p) ∣ Nat.lcmUpto X := by
  set r : ℚ := (∑ n ∈ A₁, (1 : ℚ) / n) - (∑ n ∈ A₂, (1 : ℚ) / n)
  have hr_dvd_L : r.den ∣ Nat.lcmUpto X := by
    dsimp only [r, Nat.lcmUpto]
    exact sub_sum_den_dvd_lcm (fun n hn => (Finset.mem_Icc.mp hn).1) hA₁ hA₂
  have hprod_dvd_L : (∏ p ∈ P_c, p) ∣ Nat.lcmUpto X := by
    refine prod_primes_dvd_of_forall_dvd P_c
      (fun p hp => (Finset.mem_filter.mp (hPc hp)).2)
      (fun p hp => ?_)
    have hpIcc : p ∈ Finset.Icc 1 X := (Finset.mem_filter.mp (hPc hp)).1
    simpa [Nat.lcmUpto] using (Finset.dvd_lcm hpIcc : id p ∣ (Finset.Icc 1 X).lcm id)
  have hcop : Nat.Coprime r.den (∏ p ∈ P_c, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp (hPc hp)).2
    rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
    let U := (Finset.Icc 1 X).filter (fun n => ¬ (p ∣ n))
    let B₁ := A₁.filter (fun n => ¬ (p ∣ n))
    let B₂ := A₂.filter (fun n => ¬ (p ∣ n))
    have hsplit1 : (∑ n ∈ A₁, (1 : ℚ) / n) =
        (∑ n ∈ A₁.filter (fun n => p ∣ n), (1 : ℚ) / n) + (∑ n ∈ B₁, (1 : ℚ) / n) := by
      have hunion : A₁ = A₁.filter (fun n => p ∣ n) ∪ B₁ := by
        ext x; simp only [B₁, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (A₁.filter (fun n => p ∣ n)) B₁ :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    have hsplit2 : (∑ n ∈ A₂, (1 : ℚ) / n) =
        (∑ n ∈ A₂.filter (fun n => p ∣ n), (1 : ℚ) / n) + (∑ n ∈ B₂, (1 : ℚ) / n) := by
      have hunion : A₂ = A₂.filter (fun n => p ∣ n) ∪ B₂ := by
        ext x; simp only [B₂, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (A₂.filter (fun n => p ∣ n)) B₂ :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    have hr_eq : r = (∑ n ∈ B₁, (1 : ℚ) / n) - (∑ n ∈ B₂, (1 : ℚ) / n) := by
      dsimp only [r]
      rw [hsplit1, hsplit2, hcancel p hp]
      ring
    have hden_dvd_U : r.den ∣ U.lcm id := by
      rw [hr_eq]
      exact sub_sum_den_dvd_lcm
        (fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
        (fun n hn => Finset.mem_filter.mpr ⟨hA₁ (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩)
        (fun n hn => Finset.mem_filter.mpr ⟨hA₂ (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩)
    intro hp_dvd_den
    exact prime_not_dvd_finset_lcm hp_prime U (fun n hn => (Finset.mem_filter.mp hn).2)
      (hp_dvd_den.trans hden_dvd_U)
  exact hcop.mul_dvd_of_dvd_of_dvd hr_dvd_L hprod_dvd_L

lemma filter_dvd_sum_eq_quotient_sum {X ℓ p : ℕ} (hp_pos : 0 < p)
    (hX_lt : X < (ℓ + 1) * p) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 X) :
    (∑ n ∈ A.filter (fun n => p ∣ n), (1 : ℚ) / n) =
      ((1 : ℚ) / (p : ℚ)) * ∑ j ∈ (Finset.Icc 1 ℓ).filter (fun j => j * p ∈ A), (1 : ℚ) / j := by
  rw [Finset.mul_sum]
  let B := (Finset.Icc 1 ℓ).filter (fun j => j * p ∈ A)
  have himg : B.image (fun j => j * p) = A.filter (fun n => p ∣ n) := by
    ext n
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨⟨_, _⟩, hjA⟩, rfl⟩
      exact ⟨hjA, dvd_mul_left p j⟩
    · rintro ⟨hnA, k, rfl⟩
      have hnI := Finset.mem_Icc.mp (hA hnA)
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hnI
        · exact hpos
      have hk_le : k ≤ ℓ := by
        have hlt : p * k < (ℓ + 1) * p := hnI.2.trans_lt hX_lt
        have hlt' : k * p < (ℓ + 1) * p := by linarith
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt')
      exact ⟨k, ⟨⟨hk1, hk_le⟩, by simpa [mul_comm] using hnA⟩, mul_comm k p⟩
  have hinj : Set.InjOn (fun j : ℕ => j * p) (B : Set ℕ) := by
    intro j1 _ j2 _ heq
    exact Nat.eq_of_mul_eq_mul_right hp_pos heq
  rw [← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

lemma sawin_five_sixths_frequently
    (hpnt : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (1 - ε) * x ≤ Chebyshev.theta x ∧ Chebyshev.psi x ≤ (1 + ε) * x)
    (hprime_int : ∀ {a b η : ℝ}, 0 ≤ a → a < b → 0 < η → ∀ᶠ X : ℝ in atTop,
      ((b - a) - η) * X ≤ ∑ p ∈ (Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop,
      ∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(5 / 6 + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| := by
  let A_opt : ℕ → Finset ℕ := fun N => (exists_min_nonunit_subset N).choose
  have hA_sub : ∀ N : ℕ, A_opt N ⊆ Finset.Icc 1 N :=
    fun N => (exists_min_nonunit_subset N).choose_spec.1
  have hA_ne : ∀ N : ℕ, (∑ n ∈ A_opt N, (1 : ℚ) / n) ≠ 1 :=
    fun N => (exists_min_nonunit_subset N).choose_spec.2.1
  have hA_min : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
      |1 - ((∑ n ∈ A_opt N, (1 : ℚ) / n : ℚ) : ℝ)| ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| :=
    fun N => (exists_min_nonunit_subset N).choose_spec.2.2
  let d : ℕ → ℝ := fun N => |1 - ((∑ n ∈ A_opt N, (1 : ℚ) / n : ℚ) : ℝ)|
  have hd_pos : ∀ N : ℕ, 0 < d N := fun N => by
    dsimp only [d]
    rw [abs_pos, sub_ne_zero]
    intro heq
    apply hA_ne N
    exact_mod_cast heq.symm
  have hd_anti : ∀ N : ℕ, d (N + 1) ≤ d N := fun N =>
    hA_min (N + 1) (A_opt N)
      ((hA_sub N).trans (Finset.Icc_subset_Icc_right (Nat.le_succ N))) (hA_ne N)
  by_cases hstab : ∃ M : ℕ, ∀ N ≥ M, d N ≤ d (N + 1)
  · obtain ⟨M, hM⟩ := hstab
    have hd_eq : ∀ N ≥ M, d N = d M := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ k hk ih => exact (le_antisymm (hd_anti k) (hM k hk)).trans ih
    have hexp_zero : Tendsto (fun N : ℕ => Real.exp (-(5 / 6 + ε) * (N : ℝ))) atTop (𝓝 0) := by
      have hneg : -(5 / 6 + ε) < 0 := by linarith
      exact Real.tendsto_exp_atBot.comp
        ((Tendsto.const_mul_atTop_of_neg hneg tendsto_id).comp tendsto_natCast_atTop_atTop)
    have hev_lt : ∀ᶠ N : ℕ in atTop, Real.exp (-(5 / 6 + ε) * (N : ℝ)) < d M :=
      (tendsto_order.mp hexp_zero).2 (d M) (hd_pos M)
    refine Filter.Eventually.frequently ?_
    filter_upwards [hev_lt, eventually_ge_atTop M] with N hlt hNM A hA hne
    calc Real.exp (-(5 / 6 + ε) * (N : ℝ)) ≤ d M := hlt.le
      _ = d N := (hd_eq N hNM).symm
      _ ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| := hA_min N A hA hne
  · push_neg at hstab
    let η : ℝ := min (ε / 4) 1
    have hη_pos : 0 < η := lt_min (by positivity) one_pos
    have hη_le_eps : 4 * η ≤ ε := by
      have : η ≤ ε / 4 := min_le_left _ _
      linarith
    have hη_le_one : η ≤ 1 := min_le_right _ _
    have hev_psi : ∀ᶠ N : ℕ in atTop, Chebyshev.psi (N : ℝ) ≤ (1 + η) * (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually ((hpnt hη_pos).mono fun _ hx => hx.2)
    have hev_int : ∀ᶠ N : ℕ in atTop,
        ((1 / 2 : ℝ) - η) * (N : ℝ) ≤
          ∑ p ∈ (Finset.Ioc ⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ N).filter Nat.Prime, Real.log (p : ℝ) := by
      have h := hprime_int (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) (η := η) (by norm_num) (by norm_num) hη_pos
      refine (tendsto_natCast_atTop_atTop.eventually h).mono fun N hN => ?_
      have hf : ⌊(1 : ℝ) * (N : ℝ)⌋₊ = N := by simp
      rw [hf] at hN
      linarith
    rw [Filter.frequently_atTop]
    intro N₀
    rw [Filter.eventually_atTop] at hev_psi hev_int
    obtain ⟨N₁, hN₁⟩ := hev_psi
    obtain ⟨N₂, hN₂⟩ := hev_int
    let M₀ : ℕ := max (max N₀ 8) (max (max N₁ N₂) (⌈(8 + 6 * Real.log 2) / ε⌉₊ + 2))
    obtain ⟨K, hKM₀, hK_strict⟩ := hstab M₀
    let N : ℕ := K + 1
    have h1a : max N₀ 8 ≤ K := (le_max_left _ _).trans hKM₀
    have h1b : max (max N₁ N₂) (⌈(8 + 6 * Real.log 2) / ε⌉₊ + 2) ≤ K := (le_max_right _ _).trans hKM₀
    have h1c : max N₁ N₂ ≤ K := (le_max_left _ _).trans h1b
    have hK_ge_N0 : N₀ ≤ K := (le_max_left _ _).trans h1a
    have hN8 : 8 ≤ N := by have := (le_max_right _ _).trans h1a; omega
    have hN_psi : Chebyshev.psi (N : ℝ) ≤ (1 + η) * (N : ℝ) :=
      hN₁ N (((le_max_left _ _).trans h1c).trans (Nat.le_succ K))
    have hN_int : ((1 / 2 : ℝ) - η) * (N : ℝ) ≤
        ∑ p ∈ (Finset.Ioc ⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ N).filter Nat.Prime, Real.log (p : ℝ) :=
      hN₂ N (((le_max_right _ _).trans h1c).trans (Nat.le_succ K))
    have hK_large : (8 + 6 * Real.log 2) / ε ≤ (K : ℝ) := by
      calc (8 + 6 * Real.log 2) / ε ≤ (⌈(8 + 6 * Real.log 2) / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := by
          have : ⌈(8 + 6 * Real.log 2) / ε⌉₊ ≤ K :=
            (Nat.le_add_right _ 2).trans ((le_max_right _ _).trans h1b)
          exact_mod_cast this
    let A₁ := A_opt N
    let A₂ := A_opt K
    have hA₁_sub : A₁ ⊆ Finset.Icc 1 N := hA_sub N
    have hA₂_sub : A₂ ⊆ Finset.Icc 1 N := (hA_sub K).trans (Finset.Icc_subset_Icc_right (Nat.le_succ K))
    have h1_sub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
      intro x hx; rw [Finset.mem_singleton.mp hx, Finset.mem_Icc]; omega
    let r₁ : ℚ := (∑ n ∈ A₁, (1 : ℚ) / n) - (∑ n ∈ ({1} : Finset ℕ), (1 : ℚ) / n)
    let r₂ : ℚ := (∑ n ∈ A₂, (1 : ℚ) / n) - (∑ n ∈ ({1} : Finset ℕ), (1 : ℚ) / n)
    let r₃ : ℚ := (∑ n ∈ A₁, (1 : ℚ) / n) - (∑ n ∈ A₂, (1 : ℚ) / n)
    have hr₁_val : |(r₁ : ℝ)| = d N := by dsimp only [r₁, d, A₁]; simp [abs_sub_comm]
    have hr₂_val : |(r₂ : ℝ)| = d K := by dsimp only [r₂, d, A₂]; simp [abs_sub_comm]
    have hr₁_ne : r₁ ≠ 0 := by
      intro h0; have : |(r₁ : ℝ)| = 0 := by simp [h0]
      linarith [hd_pos N, hr₁_val]
    have hr₂_ne : r₂ ≠ 0 := by
      intro h0; have : |(r₂ : ℝ)| = 0 := by simp [h0]
      linarith [hd_pos K, hr₂_val]
    have hr₃_ne : r₃ ≠ 0 := by
      intro h0
      have heq_r : r₁ = r₂ := by dsimp only [r₁, r₂, r₃] at h0 ⊢; linarith
      have : d N = d K := by rw [← hr₁_val, ← hr₂_val, heq_r]
      linarith [hK_strict]
    let P_top := (Finset.Ioc ⌊(1 / 2 : ℝ) * (N : ℝ)⌋₊ N).filter Nat.Prime
    have hPtop_sub : P_top ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
      intro p hp
      simp only [P_top, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    let P₁ := P_top.filter (fun p => p ∉ A₁)
    let P₂ := (P_top \ P₁).filter (fun p => p ∉ A₂)
    let P₃ := (P_top \ P₁) \ P₂
    have hprod_part : (∏ p ∈ P₁, p) * (∏ p ∈ P₂, p) * (∏ p ∈ P₃, p) = ∏ p ∈ P_top, p := by
      have hd23 : Disjoint P₂ P₃ := Finset.disjoint_sdiff
      have hu23 : P₂ ∪ P₃ = P_top \ P₁ := by
        ext p; simp only [P₂, P₃, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hd1 : Disjoint P₁ (P_top \ P₁) := Finset.disjoint_sdiff
      have hu1 : P₁ ∪ (P_top \ P₁) = P_top := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      rw [mul_assoc, ← Finset.prod_union hd23, hu23, ← Finset.prod_union hd1, hu1]
    have hp_gt_half : ∀ p ∈ P_top, N < 2 * p := by
      intro p hp
      simp only [P_top, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hgt_real : (1 / 2 : ℝ) * (N : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hp.1.1
      have : (N : ℝ) < 2 * (p : ℝ) := by linarith
      exact_mod_cast this
    have hp_only_mult : ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N → ∀ p ∈ P_top,
        ∀ n ∈ A, p ∣ n → n = p := by
      intro A hAs p hp_top n hnA ⟨k, hnk⟩
      have hnI := Finset.mem_Icc.mp (hAs hnA)
      have h2p := hp_gt_half p hp_top
      have hk1 : k = 1 := by nlinarith [hnI.1, hnI.2, hnk, h2p]
      rw [hnk, hk1, mul_one]
    have hdvd1 : r₁.den * (∏ p ∈ P₁, p) ∣ Nat.lcmUpto N := by
      refine den_sub_mul_prod_cancel_dvd_lcm hA₁_sub h1_sub
        ((Finset.filter_subset _ _).trans hPtop_sub) fun p hp => ?_
      have hp_top : p ∈ P_top := (Finset.mem_filter.mp hp).1
      have hp_not : p ∉ A₁ := (Finset.mem_filter.mp hp).2
      have hf1 : A₁.filter (fun n => p ∣ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hpn
        have heq := hp_only_mult A₁ hA₁_sub p hp_top n hn hpn
        exact hp_not (heq ▸ hn)
      have hf0 : ({1} : Finset ℕ).filter (fun n => p ∣ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hpn; rw [Finset.mem_singleton.mp hn] at hpn
        have hp_gt2 : 1 < p := by have := hp_gt_half p hp_top; omega
        have := Nat.le_of_dvd one_pos hpn; omega
      rw [hf1, hf0]
    have hdvd2 : r₂.den * (∏ p ∈ P₂, p) ∣ Nat.lcmUpto N := by
      refine den_sub_mul_prod_cancel_dvd_lcm hA₂_sub h1_sub
        ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hPtop_sub)) fun p hp => ?_
      have hp_top : p ∈ P_top := Finset.sdiff_subset (Finset.mem_filter.mp hp).1
      have hp_not : p ∉ A₂ := (Finset.mem_filter.mp hp).2
      have hf2 : A₂.filter (fun n => p ∣ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hpn
        have heq := hp_only_mult A₂ hA₂_sub p hp_top n hn hpn
        exact hp_not (heq ▸ hn)
      have hf0 : ({1} : Finset ℕ).filter (fun n => p ∣ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hpn; rw [Finset.mem_singleton.mp hn] at hpn
        have hp_gt2 : 1 < p := by have := hp_gt_half p hp_top; omega
        have := Nat.le_of_dvd one_pos hpn; omega
      rw [hf2, hf0]
    have hdvd3 : r₃.den * (∏ p ∈ P₃, p) ∣ Nat.lcmUpto N := by
      refine den_sub_mul_prod_cancel_dvd_lcm hA₁_sub hA₂_sub
        (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hPtop_sub)) fun p hp => ?_
      have hp_s1 := (Finset.mem_sdiff.mp hp).1
      have hp_notP2 := (Finset.mem_sdiff.mp hp).2
      have hp_top : p ∈ P_top := (Finset.mem_sdiff.mp hp_s1).1
      have hp_in1 : p ∈ A₁ := by
        by_contra hnot1
        exact (Finset.mem_sdiff.mp hp_s1).2 (Finset.mem_filter.mpr ⟨hp_top, hnot1⟩)
      have hp_in2 : p ∈ A₂ := by
        by_contra hnot2
        exact hp_notP2 (Finset.mem_filter.mpr ⟨hp_s1, hnot2⟩)
      have hf_eq : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → p ∈ A → A.filter (fun n => p ∣ n) = {p} := by
        intro A hAs hpA
        ext n; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hnA, hpn⟩ => hp_only_mult A hAs p hp_top n hnA hpn,
          fun hnp => ⟨hnp ▸ hpA, hnp ▸ dvd_rfl⟩⟩
      rw [hf_eq A₁ hA₁_sub hp_in1, hf_eq A₂ hA₂_sub hp_in2]
    have hdvd_cube : (r₁.den * r₂.den * r₃.den) * (∏ p ∈ P_top, p) ∣ (Nat.lcmUpto N) ^ 3 := by
      have hmul := mul_dvd_mul (mul_dvd_mul hdvd1 hdvd2) hdvd3
      have hrearr : (r₁.den * ∏ p ∈ P₁, p) * (r₂.den * ∏ p ∈ P₂, p) * (r₃.den * ∏ p ∈ P₃, p) =
          (r₁.den * r₂.den * r₃.den) * ((∏ p ∈ P₁, p) * (∏ p ∈ P₂, p) * (∏ p ∈ P₃, p)) := by ring
      have hpow3 : Nat.lcmUpto N * Nat.lcmUpto N * Nat.lcmUpto N = (Nat.lcmUpto N) ^ 3 := by ring
      rw [hrearr, hprod_part, hpow3] at hmul
      exact hmul
    have hL3_pos : 0 < (Nat.lcmUpto N) ^ 3 := pow_pos (Nat.lcmUpto_pos N) 3
    have hle_nat : (r₁.den * r₂.den * r₃.den) * (∏ p ∈ P_top, p) ≤ (Nat.lcmUpto N) ^ 3 :=
      Nat.le_of_dvd hL3_pos hdvd_cube
    have hprod_pos : 0 < ∏ p ∈ P_top, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    have hden_pos : 0 < r₁.den * r₂.den * r₃.den := mul_pos (mul_pos r₁.pos r₂.pos) r₃.pos
    have hlog_le : Real.log ((r₁.den * r₂.den * r₃.den : ℕ) : ℝ) +
        (∑ p ∈ P_top, Real.log (p : ℝ)) ≤ 3 * Chebyshev.psi (N : ℝ) := by
      have hlog_prod : Real.log ((∏ p ∈ P_top, p : ℕ) : ℝ) = ∑ p ∈ P_top, Real.log (p : ℝ) := by
        push_cast
        exact Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
      have hlog_L3 : Real.log (((Nat.lcmUpto N) ^ 3 : ℕ) : ℝ) = 3 * Chebyshev.psi (N : ℝ) := by
        push_cast
        rw [Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto]
        push_cast; ring
      have hlog_ineq := Real.log_le_log
        (Nat.cast_pos.mpr (mul_pos hden_pos hprod_pos)) (Nat.cast_le.mpr hle_nat)
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hden_pos.ne') (Nat.cast_ne_zero.mpr hprod_pos.ne'),
        hlog_prod, hlog_L3] at hlog_ineq
      exact hlog_ineq
    have hdK_ge1 : (1 : ℝ) / (2 * (r₁.den : ℝ)) ≤ d K := by
      have h1 := abs_rat_ge_inv_den hr₁_ne
      rw [hr₁_val] at h1
      have hp1 : (0 : ℝ) < (r₁.den : ℝ) := Nat.cast_pos.mpr r₁.pos
      exact (one_div_le_one_div_of_le hp1 (by linarith)).trans (h1.trans hK_strict.le)
    have hdK_ge2 : (1 : ℝ) / (2 * (r₂.den : ℝ)) ≤ d K := by
      have h2 := abs_rat_ge_inv_den hr₂_ne
      rw [hr₂_val] at h2
      have hp2 : (0 : ℝ) < (r₂.den : ℝ) := Nat.cast_pos.mpr r₂.pos
      exact (one_div_le_one_div_of_le hp2 (by linarith)).trans h2
    have hdK_ge3 : (1 : ℝ) / (2 * (r₃.den : ℝ)) ≤ d K := by
      have h3 := abs_rat_ge_inv_den hr₃_ne
      have htri : |(r₃ : ℝ)| ≤ d N + d K := by
        have heq3 : (r₃ : ℝ) = (r₁ : ℝ) - (r₂ : ℝ) := by dsimp only [r₁, r₂, r₃]; push_cast; ring
        rw [heq3, ← hr₁_val, ← hr₂_val]
        exact abs_sub _ _
      have h2dK : (1 : ℝ) / (r₃.den : ℝ) ≤ 2 * d K := by linarith [h3, htri, hK_strict]
      have hp3 : (0 : ℝ) < (r₃.den : ℝ) := Nat.cast_pos.mpr r₃.pos
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r₃.den : ℝ))]
      rw [div_le_iff₀ hp3] at h2dK
      linarith
    have h2dK_pos : 0 < 2 * d K := by linarith [hd_pos K]
    have hlog_prod_den : -3 * Real.log (2 * d K) ≤ Real.log ((r₁.den * r₂.den * r₃.den : ℕ) : ℝ) := by
      have hle_i : ∀ q : ℕ, 0 < q → (1 : ℝ) / (2 * (q : ℝ)) ≤ d K → -Real.log (2 * d K) ≤ Real.log (q : ℝ) := by
        intro q hq hdq
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        have h1 : 1 ≤ (2 * d K) * (q : ℝ) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))] at hdq; linarith
        have hlog1 := Real.log_le_log one_pos h1
        rw [Real.log_one, Real.log_mul h2dK_pos.ne' hq_pos.ne'] at hlog1
        linarith
      have hl1 := hle_i r₁.den r₁.pos hdK_ge1
      have hl2 := hle_i r₂.den r₂.pos hdK_ge2
      have hl3 := hle_i r₃.den r₃.pos hdK_ge3
      push_cast
      rw [Real.log_mul (mul_pos (Nat.cast_pos.mpr r₁.pos) (Nat.cast_pos.mpr r₂.pos)).ne'
        (Nat.cast_pos.mpr r₃.pos).ne',
        Real.log_mul (Nat.cast_pos.mpr r₁.pos).ne' (Nat.cast_pos.mpr r₂.pos).ne']
      linarith only [hl1, hl2, hl3]
    have hN_eq : (N : ℝ) = (K : ℝ) + 1 := by dsimp only [N]; push_cast; ring
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hlog_dK_ge : -(5 / 6 + ε) * (K : ℝ) ≤ Real.log (d K) := by
      have hcomb0 : -3 * Real.log (2 * d K) ≤ 3 * ((1 + η) * (N : ℝ)) - ((1 / 2 : ℝ) - η) * (N : ℝ) := by
        dsimp only [P_top] at hlog_le
        linarith only [hlog_prod_den, hlog_le, hN_psi, hN_int]
      have hcomb1 : -3 * Real.log (2 * d K) ≤ (5 / 2 + 4 * η) * ((K : ℝ) + 1) := by
        have hring : 3 * ((1 + η) * (N : ℝ)) - ((1 / 2 : ℝ) - η) * (N : ℝ) =
            (5 / 2 + 4 * η) * ((K : ℝ) + 1) := by rw [hN_eq]; ring
        linarith only [hcomb0, hring]
      have hlog2d : Real.log (2 * d K) = Real.log 2 + Real.log (d K) :=
        Real.log_mul (by norm_num) (hd_pos K).ne'
      have hK_eps : 8 + 6 * Real.log 2 ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hK_large
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith only [hcomb1, hlog2d, hη_le_eps, hη_le_one, hK_eps, hK_nn, hlog2_nn]
    refine ⟨K, hK_ge_N0, fun A hA hne => ?_⟩
    have hexp_le : Real.exp (-(5 / 6 + ε) * (K : ℝ)) ≤ d K := by
      calc Real.exp (-(5 / 6 + ε) * (K : ℝ))
          ≤ Real.exp (Real.log (d K)) := Real.exp_le_exp.mpr hlog_dK_ge
        _ = d K := Real.exp_log (hd_pos K)
    exact hexp_le.trans (hA_min K A hA hne)

/- ### Will Sawin's Collision-Series Constant Cap (`c ≤ 1 - ∑_{ℓ=1}^L 1/(ℓ(ℓ+1) C_ℓ) ≤ 111/160`) -/

lemma sq_sum_le_card_mul_sum_sq {α : Type*} (V : Finset α) (g : α → ℝ) :
    (∑ v ∈ V, g v) ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V, (g v) ^ 2 := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_insert ha]
    push_cast
    rcases Nat.eq_zero_or_pos s.card with hk0 | hk_pos
    · have hemp : s = ∅ := Finset.card_eq_zero.mp hk0
      subst hemp
      simp
    · set k : ℝ := (s.card : ℝ)
      set S : ℝ := ∑ v ∈ s, g v
      set Q : ℝ := ∑ v ∈ s, (g v) ^ 2
      have hk_r : 0 < k := Nat.cast_pos.mpr hk_pos
      have hident : k * ((k + 1) * ((g a) ^ 2 + Q) - (g a + S) ^ 2) =
          (k * g a - S) ^ 2 + (k + 1) * (k * Q - S ^ 2) := by ring
      have hnonneg : 0 ≤ k * ((k + 1) * ((g a) ^ 2 + Q) - (g a + S) ^ 2) := by
        rw [hident]
        have hsq : 0 ≤ (k * g a - S) ^ 2 := sq_nonneg _
        have hih : 0 ≤ k * Q - S ^ 2 := by linarith only [ih]
        have hk1 : 0 < k + 1 := by linarith only [hk_r]
        nlinarith only [hsq, hih, hk1]
      nlinarith only [hnonneg, hk_r]

lemma collision_pairs_ge_card_sq {I : Finset ℕ} {V : Finset ℚ} {σ : ℕ → ℚ}
    (hσ : ∀ n ∈ I, σ n ∈ V) :
    (I.card : ℝ) ^ 2 ≤
      (V.card : ℝ) * ((((I ×ˢ I).filter (fun xy => σ xy.1 = σ xy.2)).card : ℕ) : ℝ) := by
  have hI_eq : I = V.biUnion (fun v => I.filter (fun n => σ n = v)) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hn => ⟨σ n, hσ n hn, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
  have hI_disj : (V : Set ℚ).PairwiseDisjoint (fun v => I.filter (fun n => σ n = v)) := by
    intro v1 _ v2 _ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => hne ?_
    exact (Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2
  have hI_card : I.card = ∑ v ∈ V, (I.filter (fun n => σ n = v)).card := by
    conv_lhs => rw [hI_eq]
    exact Finset.card_biUnion hI_disj
  have hP_eq : (I ×ˢ I).filter (fun xy => σ xy.1 = σ xy.2) =
      V.biUnion (fun v => (I.filter (fun n => σ n = v)) ×ˢ (I.filter (fun n => σ n = v))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨σ x, hσ x hx, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
    · rintro ⟨v, _, ⟨hx, hxv⟩, ⟨hy, hyv⟩⟩
      exact ⟨⟨hx, hy⟩, hxv.trans hyv.symm⟩
  have hP_disj : (V : Set ℚ).PairwiseDisjoint
      (fun v => (I.filter (fun n => σ n = v)) ×ˢ (I.filter (fun n => σ n = v))) := by
    intro v1 _ v2 _ hne
    refine Finset.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 => hne ?_
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx2).1).2
    exact h1.symm.trans h2
  have hP_card : ((I ×ˢ I).filter (fun xy => σ xy.1 = σ xy.2)).card =
      ∑ v ∈ V, (I.filter (fun n => σ n = v)).card ^ 2 := by
    conv_lhs => rw [hP_eq]
    rw [Finset.card_biUnion hP_disj]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_product, sq]
  have hcs := sq_sum_le_card_mul_sum_sq V (fun v => ((I.filter (fun n => σ n = v)).card : ℝ))
  have hI_cast : (I.card : ℝ) = ∑ v ∈ V, ((I.filter (fun n => σ n = v)).card : ℝ) := by
    rw [hI_card, Nat.cast_sum]
  have hP_cast : ((((I ×ˢ I).filter (fun xy => σ xy.1 = σ xy.2)).card : ℕ) : ℝ) =
      ∑ v ∈ V, ((I.filter (fun n => σ n = v)).card : ℝ) ^ 2 := by
    rw [hP_card, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast; rfl
  rw [hI_cast, hP_cast]
  exact hcs

lemma injOn_unit_sums_upto_five :
    Set.InjOn (fun B : Finset ℕ => ∑ j ∈ B, (1 : ℚ) / j)
      ((Finset.Icc 1 5).powerset : Set (Finset ℕ)) := by
  intro B₁ hB₁ B₂ hB₂ heq
  have hsub1 : B₁ ⊆ Finset.Icc 1 5 := Finset.mem_powerset.mp hB₁
  have hsub2 : B₂ ⊆ Finset.Icc 1 5 := Finset.mem_powerset.mp hB₂
  let ind : Finset ℕ → ℕ → ℕ := fun B j => if j ∈ B then 1 else 0
  have hind_le : ∀ B j, ind B j ≤ 1 := fun B j => by
    dsimp only [ind]; split_ifs <;> omega
  have hind_eq_iff : ∀ j : ℕ, ind B₁ j = ind B₂ j → (j ∈ B₁ ↔ j ∈ B₂) := fun j h => by
    dsimp only [ind] at h
    by_cases h1 : j ∈ B₁ <;> by_cases h2 : j ∈ B₂ <;> simp [h1, h2] at h ⊢
  have hw_eq : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 5 →
      (60 : ℚ) * (∑ j ∈ B, (1 : ℚ) / j) =
        ((60 * ind B 1 + 30 * ind B 2 + 20 * ind B 3 + 15 * ind B 4 + 12 * ind B 5 : ℕ) : ℚ) := by
    intro B hBs
    have hB_filt : B = (Finset.Icc 1 5).filter (fun j => j ∈ B) := by
      ext j; simp only [Finset.mem_filter]; exact ⟨fun hj => ⟨hBs hj, hj⟩, fun ⟨_, hj⟩ => hj⟩
    conv_lhs => rw [hB_filt]
    rw [Finset.sum_filter, Finset.mul_sum]
    have hI5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    rw [hI5]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
      Finset.sum_singleton]
    have t1 : (60 : ℚ) * (if 1 ∈ B then (1 : ℚ) / (1 : ℕ) else 0) = ((60 * ind B 1 : ℕ) : ℚ) := by
      dsimp only [ind]; by_cases h : 1 ∈ B <;> simp [h]
    have t2 : (60 : ℚ) * (if 2 ∈ B then (1 : ℚ) / (2 : ℕ) else 0) = ((30 * ind B 2 : ℕ) : ℚ) := by
      dsimp only [ind]; by_cases h : 2 ∈ B <;> simp [h] <;> norm_num
    have t3 : (60 : ℚ) * (if 3 ∈ B then (1 : ℚ) / (3 : ℕ) else 0) = ((20 * ind B 3 : ℕ) : ℚ) := by
      dsimp only [ind]; by_cases h : 3 ∈ B <;> simp [h] <;> norm_num
    have t4 : (60 : ℚ) * (if 4 ∈ B then (1 : ℚ) / (4 : ℕ) else 0) = ((15 * ind B 4 : ℕ) : ℚ) := by
      dsimp only [ind]; by_cases h : 4 ∈ B <;> simp [h] <;> norm_num
    have t5 : (60 : ℚ) * (if 5 ∈ B then (1 : ℚ) / (5 : ℕ) else 0) = ((12 * ind B 5 : ℕ) : ℚ) := by
      dsimp only [ind]; by_cases h : 5 ∈ B <;> simp [h] <;> norm_num
    rw [t1, t2, t3, t4, t5]
    push_cast; ring
  have h60 : (60 : ℚ) * (∑ j ∈ B₁, (1 : ℚ) / j) = (60 : ℚ) * (∑ j ∈ B₂, (1 : ℚ) / j) :=
    congrArg ((60 : ℚ) * ·) heq
  rw [hw_eq B₁ hsub1, hw_eq B₂ hsub2] at h60
  have hnat : 60 * ind B₁ 1 + 30 * ind B₁ 2 + 20 * ind B₁ 3 + 15 * ind B₁ 4 + 12 * ind B₁ 5 =
      60 * ind B₂ 1 + 30 * ind B₂ 2 + 20 * ind B₂ 3 + 15 * ind B₂ 4 + 12 * ind B₂ 5 :=
    Nat.cast_injective h60
  have hall : ind B₁ 1 = ind B₂ 1 ∧ ind B₁ 2 = ind B₂ 2 ∧ ind B₁ 3 = ind B₂ 3 ∧
      ind B₁ 4 = ind B₂ 4 ∧ ind B₁ 5 = ind B₂ 5 := by
    have b11 := hind_le B₁ 1; have b12 := hind_le B₁ 2; have b13 := hind_le B₁ 3
    have b14 := hind_le B₁ 4; have b15 := hind_le B₁ 5
    have b21 := hind_le B₂ 1; have b22 := hind_le B₂ 2; have b23 := hind_le B₂ 3
    have b24 := hind_le B₂ 4; have b25 := hind_le B₂ 5
    omega
  ext j
  by_cases hj : j ∈ Finset.Icc 1 5
  · have hI5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    rw [hI5] at hj
    fin_cases hj
    · exact hind_eq_iff 1 hall.1
    · exact hind_eq_iff 2 hall.2.1
    · exact hind_eq_iff 3 hall.2.2.1
    · exact hind_eq_iff 4 hall.2.2.2.1
    · exact hind_eq_iff 5 hall.2.2.2.2
  · exact ⟨fun h1 => False.elim (hj (hsub1 h1)), fun h2 => False.elim (hj (hsub2 h2))⟩

lemma card_distinct_sums_eq_two_pow {ℓ : ℕ} (hℓ : ℓ ≤ 5) :
    (((Finset.Icc 1 ℓ).powerset.image (fun B : Finset ℕ => ∑ j ∈ B, (1 : ℚ) / j)).card : ℝ) =
      (2 : ℝ) ^ ℓ := by
  have hsub : ((Finset.Icc 1 ℓ).powerset : Set (Finset ℕ)) ⊆
      ((Finset.Icc 1 5).powerset : Set (Finset ℕ)) := by
    intro B hB
    rw [Finset.mem_coe, Finset.mem_powerset] at hB ⊢
    exact hB.trans (Finset.Icc_subset_Icc_right hℓ)
  have hinj := injOn_unit_sums_upto_five.mono hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, Nat.card_Icc]
  have : ℓ + 1 - 1 = ℓ := by omega
  rw [this]
  push_cast; rfl

lemma eventually_forall_finset {α β : Type*} [Preorder α] [IsDirected α (· ≤ ·)] [Nonempty α]
    (S : Finset β) {P : β → α → Prop}
    (h : ∀ b ∈ S, ∀ᶠ x : α in atTop, P b x) :
    ∀ᶠ x : α in atTop, ∀ b ∈ S, P b x := by
  induction S using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hb => False.elim (Finset.notMem_empty _ hb)
  | @insert a s _ ih =>
    have ha := h a (Finset.mem_insert_self a s)
    have hs := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    filter_upwards [ha, hs] with x hxa hxs b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hxa
    · exact hxs b hbs

/-- Will Sawin's Collision-Series Constant Cap (`02 Jul 2025`): any positive rate `c > 0`
satisfying the two-sided exponential approximation of `Erdos311` must satisfy
`c ≤ 1 - ∑_{ℓ=1}^L 1 / (ℓ(ℓ+1) |Σ_ℓ|)` for **every** `L ≥ 1`. -/
lemma sawin_collision_series_cap
    (hpnt : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (1 - ε) * x ≤ Chebyshev.theta x ∧ Chebyshev.psi x ≤ (1 + ε) * x)
    (hprime_int : ∀ {a b η : ℝ}, 0 ≤ a → a < b → 0 < η → ∀ᶠ X : ℝ in atTop,
      ((b - a) - η) * X ≤ ∑ p ∈ (Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    {c : ℝ} (hc_pos : 0 < c)
    (h_approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ∧
      (∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
        |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ))))
    (L : ℕ) (hL : 1 ≤ L) :
    c ≤ 1 - ∑ ℓ ∈ Finset.Icc 1 L,
      1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) *
        (((Finset.Icc 1 ℓ).powerset.image (fun B : Finset ℕ => ∑ j ∈ B, (1 : ℚ) / j)).card : ℝ)) := by
  let sumQ : Finset ℕ → ℚ := fun B => ∑ j ∈ B, (1 : ℚ) / j
  let V_set : ℕ → Finset ℚ := fun ℓ => (Finset.Icc 1 ℓ).powerset.image sumQ
  let C : ℕ → ℝ := fun ℓ => ((V_set ℓ).card : ℝ)
  have hC_ge1 : ∀ ℓ : ℕ, 1 ≤ C ℓ := fun ℓ => by
    have hne : (V_set ℓ).Nonempty := ⟨sumQ ∅, Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset _, rfl⟩⟩
    have h1 : 1 ≤ (V_set ℓ).card := Finset.Nonempty.card_pos hne
    dsimp only [C]
    exact_mod_cast h1
  have hC_le_pow : ∀ ℓ ∈ Finset.Icc 1 L, C ℓ ≤ (2 : ℝ) ^ L := fun ℓ hℓ => by
    have hℓL : ℓ ≤ L := (Finset.mem_Icc.mp hℓ).2
    have hcard : (V_set ℓ).card ≤ 2 ^ L := by
      calc (V_set ℓ).card ≤ (Finset.Icc 1 ℓ).powerset.card := Finset.card_image_le
        _ = 2 ^ (Finset.Icc 1 ℓ).card := Finset.card_powerset _
        _ ≤ 2 ^ L := by
          rw [Nat.card_Icc]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [C]
    calc ((V_set ℓ).card : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      _ = (2 : ℝ) ^ L := by push_cast; rfl
  set σ_L : ℝ := ∑ ℓ ∈ Finset.Icc 1 L, 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * C ℓ)
  by_contra! hgt
  let η : ℝ := (c - (1 - σ_L)) / 8
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hgt]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let α : ℝ := min (1 / 4) (η / (2 * (c + 1)))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_q : α ≤ 1 / 4 := min_le_left _ _
  have hcα_le : c * α ≤ η / 2 := by
    have hle : α ≤ η / (2 * (c + 1)) := min_le_right _ _
    have hmul : 2 * (c + 1) * α ≤ η := by
      have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (c + 1))
      field_simp [(by positivity : (2 * (c + 1)) ≠ 0)] at h1
      exact h1
    nlinarith only [hmul, hα_pos]
  let β : ℝ := min (1 / 4) (min (η / (2 * (L : ℝ))) (1 / (2 * (2 : ℝ) ^ L)))
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hβ_le_q : β ≤ 1 / 4 := min_le_left _ _
  have hLβ_le : (L : ℝ) * β ≤ η / 2 := by
    have hle : β ≤ η / (2 * (L : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (L : ℝ))
    field_simp [hL_pos.ne'] at h1
    linarith only [h1]
  have hβ_lt_invC : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ 1 / C ℓ - β := fun ℓ hℓ => by
    have hC_pos : 0 < C ℓ := zero_lt_one.trans_le (hC_ge1 ℓ)
    have hpow : 1 / (2 : ℝ) ^ L ≤ 1 / C ℓ :=
      one_div_le_one_div_of_le hC_pos (hC_le_pow ℓ hℓ)
    have hβ_pow : β ≤ 1 / (2 * (2 : ℝ) ^ L) := (min_le_right _ _).trans (min_le_right _ _)
    have hhalf : 1 / (2 * (2 : ℝ) ^ L) ≤ 1 / (2 : ℝ) ^ L :=
      one_div_le_one_div_of_le (by positivity) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) L])
    linarith only [hpow, hβ_pow, hhalf]
  let ε_c : ℝ := min (c / 2) (min η (c * α * β / 16))
  have hεc_pos : 0 < ε_c := lt_min (half_pos hc_pos) (lt_min hη_pos (by positivity))
  have hεc_le_half : ε_c ≤ c / 2 := min_le_left _ _
  have hεc_le_η : ε_c ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have h4εc_le : 4 * ε_c / c ≤ α * β / 4 := by
    have hle : ε_c ≤ c * α * β / 16 := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ hc_pos]
    linarith only [hle]
  let δ_p : ℝ := η / (2 * (L : ℝ))
  have hδp_pos : 0 < δ_p := by positivity
  -- Minimal error `d N`
  let A_opt : ℕ → Finset ℕ := fun N => (exists_min_nonunit_subset N).choose
  have hA_sub : ∀ N : ℕ, A_opt N ⊆ Finset.Icc 1 N :=
    fun N => (exists_min_nonunit_subset N).choose_spec.1
  have hA_ne : ∀ N : ℕ, (∑ n ∈ A_opt N, (1 : ℚ) / n) ≠ 1 :=
    fun N => (exists_min_nonunit_subset N).choose_spec.2.1
  have hA_min : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
      |1 - ((∑ n ∈ A_opt N, (1 : ℚ) / n : ℚ) : ℝ)| ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| :=
    fun N => (exists_min_nonunit_subset N).choose_spec.2.2
  let d : ℕ → ℝ := fun N => |1 - ((∑ n ∈ A_opt N, (1 : ℚ) / n : ℚ) : ℝ)|
  -- Gather eventual bounds
  have hev_psi : ∀ᶠ X : ℕ in atTop, Chebyshev.psi (X : ℝ) ≤ (1 + η) * (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually ((hpnt hη_pos).mono fun _ hx => hx.2)
  have hev_primes : ∀ᶠ X : ℕ in atTop, ∀ ℓ ∈ Finset.Icc 1 L,
      ((1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) - δ_p) * (X : ℝ) ≤
        ∑ p ∈ (Finset.Ioc ⌊(1 / ((ℓ : ℝ) + 1)) * (X : ℝ)⌋₊ ⌊(1 / (ℓ : ℝ)) * (X : ℝ)⌋₊).filter Nat.Prime,
          Real.log (p : ℝ) := by
    refine eventually_forall_finset (Finset.Icc 1 L) fun ℓ hℓ => ?_
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
    have h_ab : (1 : ℝ) / ((ℓ : ℝ) + 1) < 1 / (ℓ : ℝ) :=
      one_div_lt_one_div_of_lt hℓ_pos (by linarith)
    have h_diff : (1 : ℝ) / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1) = 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by
      field_simp [hℓ_pos.ne', (by positivity : ((ℓ : ℝ) + 1) ≠ 0)]
      ring
    have hev := tendsto_natCast_atTop_atTop.eventually
      (hprime_int (by positivity) h_ab hδp_pos)
    exact hev.mono fun X hX => by rwa [h_diff] at hX
  have hev_approx := h_approx ε_c hεc_pos
  rw [Filter.eventually_atTop] at hev_psi hev_primes hev_approx
  obtain ⟨X₁, hX₁⟩ := hev_psi
  obtain ⟨X₂, hX₂⟩ := hev_primes
  obtain ⟨N₀, hN₀⟩ := hev_approx
  -- Pick `X` sufficiently large
  let X : ℕ := max (max X₁ X₂)
    (max (⌈(2 * (N₀ : ℝ) + 16) / (1 - α)⌉₊ + 16)
         (max (⌈(16 / β + 16) / α⌉₊ + 16) (⌈Real.log 2 / η⌉₊ + 16)))
  have hX_ge1 : X₁ ≤ X := (le_max_left _ _).trans (le_max_left _ _)
  have hX_ge2 : X₂ ≤ X := (le_max_right _ _).trans (le_max_left _ _)
  have hX_r1 : ⌈(2 * (N₀ : ℝ) + 16) / (1 - α)⌉₊ + 16 ≤ X :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hX_r2 : ⌈(16 / β + 16) / α⌉₊ + 16 ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX_r3 : ⌈Real.log 2 / η⌉₊ + 16 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_psi : Chebyshev.psi (X : ℝ) ≤ (1 + η) * (X : ℝ) := hX₁ X hX_ge1
  have hX_primes := hX₂ X hX_ge2
  have hlog2_le : Real.log 2 ≤ η * (X : ℝ) := by
    have h1 : Real.log 2 / η ≤ (X : ℝ) := by
      calc Real.log 2 / η ≤ (⌈Real.log 2 / η⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (X : ℝ) := by exact_mod_cast (Nat.le_add_right _ 16).trans hX_r3
    have h2 := (div_le_iff₀ hη_pos).mp h1
    linarith only [h2]
  have hαX_ge : 16 / β + 16 ≤ α * (X : ℝ) := by
    have h1 : (16 / β + 16) / α ≤ (X : ℝ) := by
      calc (16 / β + 16) / α ≤ (⌈(16 / β + 16) / α⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (X : ℝ) := by exact_mod_cast (Nat.le_add_right _ 16).trans hX_r2
    have h2 := (div_le_iff₀ hα_pos).mp h1
    linarith only [h2]
  have h1mα_ge : 2 * (N₀ : ℝ) + 16 ≤ (1 - α) * (X : ℝ) := by
    have h1mα_pos : 0 < 1 - α := by linarith only [hα_le_q]
    have h1 : (2 * (N₀ : ℝ) + 16) / (1 - α) ≤ (X : ℝ) := by
      calc (2 * (N₀ : ℝ) + 16) / (1 - α) ≤ (⌈(2 * (N₀ : ℝ) + 16) / (1 - α)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (X : ℝ) := by exact_mod_cast (Nat.le_add_right _ 16).trans hX_r1
    have h2 := (div_le_iff₀ h1mα_pos).mp h1
    linarith only [h2]
  -- Interval `I := Finset.Icc M X` of cardinality `K := ⌊α * X⌋₊`
  let K : ℕ := ⌊α * (X : ℝ)⌋₊
  have hK_le_αX : (K : ℝ) ≤ α * (X : ℝ) := Nat.floor_le (by positivity)
  have hK_gt_sub1 : α * (X : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hK_ge4 : 4 ≤ K := by
    have : (4 : ℝ) < (K : ℝ) := by
      have : 0 < 16 / β := by positivity
      linarith only [hαX_ge, hK_gt_sub1, this]
    exact_mod_cast this.le
  have hK_pos : 0 < K := by omega
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_le_X : K ≤ X := by
    have : (K : ℝ) ≤ (X : ℝ) := hK_le_αX.trans (by nlinarith only [hα_le_q, hX_pos])
    exact_mod_cast this
  have hK_ge_half : (α / 2) * (X : ℝ) ≤ (K : ℝ) := by
    have : 0 < 16 / β := by positivity
    linarith only [hαX_ge, hK_gt_sub1, this]
  have hβK_ge4 : 4 ≤ β * (K : ℝ) := by
    have h8pos : (0 : ℝ) ≤ 8 / β := by positivity
    have h16_eq : 16 / β = 2 * (8 / β) := by ring
    have h1 : 8 / β ≤ (K : ℝ) := by linarith only [hαX_ge, hK_gt_sub1, h8pos, h16_eq]
    have h2 := (div_le_iff₀ hβ_pos).mp h1
    linarith only [h2]
  let M : ℕ := X + 1 - K
  have hM_le_X : M ≤ X := by omega
  have hM_ge_1mα : (1 - α) * (X : ℝ) ≤ (M : ℝ) := by
    have hMX : (M : ℝ) = (X : ℝ) + 1 - (K : ℝ) := by
      have h1 : M + K = X + 1 := by omega
      have h2 : (M : ℝ) + (K : ℝ) = (X : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h2]
    linarith only [hMX, hK_le_αX]
  have hM_ge_N0 : N₀ ≤ M := by
    have : (N₀ : ℝ) ≤ (M : ℝ) := by
      have hN0_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      linarith only [h1mα_ge, hM_ge_1mα, hN0_nn]
    exact_mod_cast this
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by
      have hN0_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
      linarith only [h1mα_ge, hM_ge_1mα, hN0_nn]
    exact_mod_cast this
  let I := Finset.Icc M X
  have hI_card : I.card = K := by
    rw [Nat.card_Icc]
    omega
  have hd_bounds_I : ∀ n ∈ I,
      Real.exp (-(c + ε_c) * (n : ℝ)) ≤ d n ∧ d n ≤ Real.exp (-(c - ε_c) * (n : ℝ)) := by
    intro n hn
    have hn_ge : N₀ ≤ n := hM_ge_N0.trans (Finset.mem_Icc.mp hn).1
    obtain ⟨hlo, A_wit, hAw_sub, hAw_ne, hAw_le⟩ := hN₀ n hn_ge
    exact ⟨hlo (A_opt n) (hA_sub n) (hA_ne n), (hA_min n A_wit hAw_sub hAw_ne).trans hAw_le⟩
  -- Step A: Level-set fiber bound `(Bad.card : ℝ) ≤ β * K ^ 2`
  let W : ℕ := ⌊(4 * ε_c / c) * (X : ℝ)⌋₊ + 1
  have hW_le_βK : (W : ℝ) ≤ β * (K : ℝ) := by
    have hfl : ((⌊(4 * ε_c / c) * (X : ℝ)⌋₊ : ℕ) : ℝ) ≤ (4 * ε_c / c) * (X : ℝ) :=
      Nat.floor_le (by positivity)
    have h1 : (4 * ε_c / c) * (X : ℝ) ≤ (α * β / 4) * (X : ℝ) :=
      mul_le_mul_of_nonneg_right h4εc_le hX_pos.le
    have h2 : (α * β / 4) * (X : ℝ) ≤ (β / 2) * (K : ℝ) := by
      have hhalf := mul_le_mul_of_nonneg_left hK_ge_half (by positivity : 0 ≤ β / 2)
      linarith only [hhalf]
    have hW_cast : (W : ℝ) = ((⌊(4 * ε_c / c) * (X : ℝ)⌋₊ : ℕ) : ℝ) + 1 := by
      dsimp only [W]; push_cast; ring
    linarith only [hW_cast, hfl, h1, h2, hβK_ge4]
  have hfib_le : ∀ x ∈ I, ((I.filter (fun n => d n = d x)).card : ℝ) ≤ (W : ℝ) := by
    intro x _
    set Fib := I.filter (fun n => d n = d x)
    rcases Finset.eq_empty_or_nonempty Fib with hemp | hne
    · rw [hemp]; simp
    · let n₀ : ℕ := Fib.min' hne
      have hn₀_mem : n₀ ∈ Fib := Finset.min'_mem Fib hne
      have hn₀_I : n₀ ∈ I := (Finset.mem_filter.mp hn₀_mem).1
      have hn₀_d : d n₀ = d x := (Finset.mem_filter.mp hn₀_mem).2
      have hsub_W : Fib ⊆ Finset.Icc n₀ (n₀ + ⌊(4 * ε_c / c) * (X : ℝ)⌋₊) := by
        intro n hn
        have hn_I : n ∈ I := (Finset.mem_filter.mp hn).1
        have hn_d : d n = d x := (Finset.mem_filter.mp hn).2
        have hn₀_le : n₀ ≤ n := Finset.min'_le Fib n hn
        refine Finset.mem_Icc.mpr ⟨hn₀_le, ?_⟩
        have hb0 := (hd_bounds_I n₀ hn₀_I).1
        have hbn := (hd_bounds_I n hn_I).2
        have hexp_le : Real.exp (-(c + ε_c) * (n₀ : ℝ)) ≤ Real.exp (-(c - ε_c) * (n : ℝ)) := by
          calc Real.exp (-(c + ε_c) * (n₀ : ℝ)) ≤ d n₀ := hb0
            _ = d n := hn₀_d.trans hn_d.symm
            _ ≤ Real.exp (-(c - ε_c) * (n : ℝ)) := hbn
        have hlin := Real.exp_le_exp.mp hexp_le
        have hn₀_le_X : (n₀ : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn₀_I).2
        have hdiff_r : ((n - n₀ : ℕ) : ℝ) ≤ (4 * ε_c / c) * (X : ℝ) := by
          have hsub_cast : ((n - n₀ : ℕ) : ℝ) = (n : ℝ) - (n₀ : ℝ) := Nat.cast_sub hn₀_le
          have hc_diff : (c / 2) * ((n : ℝ) - (n₀ : ℝ)) ≤ 2 * ε_c * (X : ℝ) := by
            have hn_ge_r : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₀_le
            nlinarith only [hlin, hεc_le_half, hn₀_le_X, hn_ge_r, hεc_pos]
          rw [hsub_cast, div_mul_eq_mul_div, le_div_iff₀ hc_pos]
          linarith only [hc_diff]
        have hdiff_fl : n - n₀ ≤ ⌊(4 * ε_c / c) * (X : ℝ)⌋₊ :=
          Nat.le_floor hdiff_r
        omega
      have hcard_le : Fib.card ≤ W := by
        calc Fib.card ≤ (Finset.Icc n₀ (n₀ + ⌊(4 * ε_c / c) * (X : ℝ)⌋₊)).card :=
              Finset.card_le_card hsub_W
          _ = W := by dsimp only [W]; rw [Nat.card_Icc]; omega
      exact_mod_cast hcard_le
  let Bad := (I ×ˢ I).filter (fun xy => d xy.1 = d xy.2)
  let Good := (I ×ˢ I).filter (fun xy => d xy.1 ≠ d xy.2)
  have hBad_le : (Bad.card : ℝ) ≤ β * (K : ℝ) ^ 2 := by
    have hBad_eq : Bad = I.biUnion (fun x => ({x} : Finset ℕ) ×ˢ (I.filter (fun y => d y = d x))) := by
      ext ⟨x, y⟩
      simp only [Bad, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨x, hx, rfl, hy, hxy.symm⟩
      · rintro ⟨u, _, rfl, hy, hyx⟩
        exact ⟨⟨‹_›, hy⟩, hyx.symm⟩
    have hBad_card : Bad.card ≤ ∑ x ∈ I, (I.filter (fun y => d y = d x)).card := by
      rw [hBad_eq]
      refine Finset.card_biUnion_le.trans ?_
      refine Finset.sum_le_sum fun x _ => ?_
      simp
    calc (Bad.card : ℝ) ≤ ∑ x ∈ I, ((I.filter (fun y => d y = d x)).card : ℝ) := by
          exact_mod_cast hBad_card
      _ ≤ ∑ _ ∈ I, (W : ℝ) := Finset.sum_le_sum hfib_le
      _ = (I.card : ℝ) * (W : ℝ) := by simp
      _ = (K : ℝ) * (W : ℝ) := by rw [hI_card]
      _ ≤ (K : ℝ) * (β * (K : ℝ)) := mul_le_mul_of_nonneg_left hW_le_βK hK_pos_r.le
      _ = β * (K : ℝ) ^ 2 := by ring
  have hGood_Bad_sum : Good.card + Bad.card = K ^ 2 := by
    have hunion : Good ∪ Bad = I ×ˢ I := by
      ext xy; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Good Bad :=
      Finset.disjoint_left.mpr fun xy h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product, hI_card, sq]
  have hGood_ne : Good.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : Good.card = 0 := by simp [hemp]
    have hBeq : (Bad.card : ℝ) = (K : ℝ) ^ 2 := by
      have : Bad.card = K ^ 2 := by omega
      exact_mod_cast this
    nlinarith only [hBad_le, hBeq, hβ_le_q, hK_pos_r]
  -- Step B: Double-counting prime-log collisions across `ℓ ∈ Icc 1 L`
  let P_int : ℕ → Finset ℕ := fun ℓ =>
    (Finset.Ioc ⌊(1 / ((ℓ : ℝ) + 1)) * (X : ℝ)⌋₊ ⌊(1 / (ℓ : ℝ)) * (X : ℝ)⌋₊).filter Nat.Prime
  have hP_disj : (Finset.Icc 1 L : Set ℕ).PairwiseDisjoint P_int := by
    intro ℓ₁ h1 ℓ₂ h2 hne
    rw [Finset.mem_coe, Finset.mem_Icc] at h1 h2
    wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
    · exact (this h2 h1 hne.symm (by omega)).symm
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [P_int, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    have hle_fl : ⌊(1 / (ℓ₂ : ℝ)) * (X : ℝ)⌋₊ ≤ ⌊(1 / ((ℓ₁ : ℝ) + 1)) * (X : ℝ)⌋₊ := by
      refine Nat.floor_le_floor ?_
      refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
      have hℓ1_pos : (0 : ℝ) < (ℓ₁ : ℝ) + 1 := by positivity
      have hle_nat : (ℓ₁ : ℝ) + 1 ≤ (ℓ₂ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      exact one_div_le_one_div_of_le hℓ1_pos hle_nat
    omega
  let P_all := (Finset.Icc 1 L).biUnion P_int
  have hPall_sub : P_all ⊆ (Finset.Icc 1 X).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨ℓ, hℓ, hpℓ⟩
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    simp only [P_int, Finset.mem_filter, Finset.mem_Ioc] at hpℓ
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpℓ.2.one_lt.le, ?_⟩, hpℓ.2⟩
    have hfl_le : ⌊(1 / (ℓ : ℝ)) * (X : ℝ)⌋₊ ≤ X := by
      have hle1 : (1 / (ℓ : ℝ)) * (X : ℝ) ≤ (X : ℝ) := by
        have hinv : (1 : ℝ) / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hℓ1) (by positivity)
        nlinarith only [hinv, hX_pos]
      exact (Nat.floor_le_floor hle1).trans_eq (Nat.floor_natCast X)
    exact hpℓ.1.2.trans hfl_le
  let P_c : ℕ × ℕ → Finset ℕ := fun xy =>
    P_all.filter (fun p =>
      (∑ n ∈ (A_opt xy.1).filter (fun n => p ∣ n), (1 : ℚ) / n) =
      (∑ n ∈ (A_opt xy.2).filter (fun n => p ∣ n), (1 : ℚ) / n))
  -- Lower bound each `p ∈ P_int ℓ` fiber in `Good`
  have hGood_p_ge : ∀ ℓ ∈ Finset.Icc 1 L, ∀ p ∈ P_int ℓ,
      (1 / C ℓ - β) * (K : ℝ) ^ 2 ≤
        (((Good.filter (fun xy => p ∈ P_c xy)).card : ℕ) : ℝ) := by
    intro ℓ hℓ p hpℓ
    have hp_all : p ∈ P_all := Finset.mem_biUnion.mpr ⟨ℓ, hℓ, hpℓ⟩
    simp only [P_int, Finset.mem_filter, Finset.mem_Ioc] at hpℓ
    have hp_pos : 0 < p := hpℓ.2.pos
    have hX_lt_lp : X < (ℓ + 1) * p := by
      have hlt_r : (1 / ((ℓ : ℝ) + 1)) * (X : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hpℓ.1.1
      have hpos_l1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
      have hmul : (X : ℝ) < ((ℓ : ℝ) + 1) * (p : ℝ) := by
        have hm := mul_lt_mul_of_pos_left hlt_r hpos_l1
        have h1 : ((ℓ : ℝ) + 1) * ((1 / ((ℓ : ℝ) + 1)) * (X : ℝ)) = (X : ℝ) := by
          rw [← mul_assoc, mul_one_div_cancel hpos_l1.ne', one_mul]
        linarith only [hm, h1]
      exact_mod_cast hmul
    let σ_p : ℕ → ℚ := fun n =>
      ∑ j ∈ (Finset.Icc 1 ℓ).filter (fun j => j * p ∈ A_opt n), (1 : ℚ) / j
    have hσ_mem : ∀ n ∈ I, σ_p n ∈ V_set ℓ := fun n _ =>
      Finset.mem_image.mpr ⟨_, Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩
    have hcs := collision_pairs_ge_card_sq hσ_mem
    rw [hI_card] at hcs
    have hC_pos : 0 < C ℓ := zero_lt_one.trans_le (hC_ge1 ℓ)
    have hcoll_ge : (K : ℝ) ^ 2 / C ℓ ≤
        ((((I ×ˢ I).filter (fun xy => σ_p xy.1 = σ_p xy.2)).card : ℕ) : ℝ) := by
      rw [div_le_iff₀ hC_pos, mul_comm]
      exact hcs
    have hsub_coll : (I ×ˢ I).filter (fun xy => σ_p xy.1 = σ_p xy.2) ⊆
        Good.filter (fun xy => p ∈ P_c xy) ∪ Bad := by
      intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_product] at hxy
      by_cases hd_eq : d xy.1 = d xy.2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hxy.1, hd_eq⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hxy.1, hd_eq⟩, ?_⟩)
        refine Finset.mem_filter.mpr ⟨hp_all, ?_⟩
        have hxX : A_opt xy.1 ⊆ Finset.Icc 1 X :=
          (hA_sub xy.1).trans (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hxy.1.1).2)
        have hyX : A_opt xy.2 ⊆ Finset.Icc 1 X :=
          (hA_sub xy.2).trans (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hxy.1.2).2)
        rw [filter_dvd_sum_eq_quotient_sum hp_pos hX_lt_lp hxX,
          filter_dvd_sum_eq_quotient_sum hp_pos hX_lt_lp hyX]
        exact congrArg (((1 : ℚ) / (p : ℚ)) * ·) hxy.2
    have hcard_union : (((I ×ˢ I).filter (fun xy => σ_p xy.1 = σ_p xy.2)).card : ℝ) ≤
        (((Good.filter (fun xy => p ∈ P_c xy)).card : ℕ) : ℝ) + (Bad.card : ℝ) := by
      have h1 := (Finset.card_le_card hsub_coll).trans (Finset.card_union_le _ _)
      exact_mod_cast h1
    have hdiv_eq : (1 / C ℓ - β) * (K : ℝ) ^ 2 = (K : ℝ) ^ 2 / C ℓ - β * (K : ℝ) ^ 2 := by ring
    linarith only [hcoll_ge, hcard_union, hBad_le, hdiv_eq]
  -- Swap double sum over `Good` and `P_all`
  have hdouble_sum :
      (K : ℝ) ^ 2 * ((σ_L - η) * (X : ℝ)) ≤
        ∑ xy ∈ Good, ∑ p ∈ P_c xy, Real.log (p : ℝ) := by
    have hswap : (∑ xy ∈ Good, ∑ p ∈ P_c xy, Real.log (p : ℝ)) =
        ∑ p ∈ P_all, (((Good.filter (fun xy => p ∈ P_c xy)).card : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have lhs_eq : ∀ xy ∈ Good, (∑ p ∈ P_c xy, Real.log (p : ℝ)) =
          ∑ p ∈ P_all, (if p ∈ P_c xy then Real.log (p : ℝ) else 0) := by
        intro xy _
        rw [← Finset.sum_filter]
        congr 1
        ext p
        simp only [P_c, Finset.mem_filter]
        tauto
      rw [Finset.sum_congr rfl lhs_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      simp
    rw [hswap]
    have hbiU : (∑ p ∈ P_all, (((Good.filter (fun xy => p ∈ P_c xy)).card : ℕ) : ℝ) * Real.log (p : ℝ)) =
        ∑ ℓ ∈ Finset.Icc 1 L, ∑ p ∈ P_int ℓ,
          (((Good.filter (fun xy => p ∈ P_c xy)).card : ℕ) : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_biUnion hP_disj
    rw [hbiU]
    have hsum_ge1 : (K : ℝ) ^ 2 * (∑ ℓ ∈ Finset.Icc 1 L, (1 / C ℓ - β) * ∑ p ∈ P_int ℓ, Real.log (p : ℝ)) ≤
        ∑ ℓ ∈ Finset.Icc 1 L, ∑ p ∈ P_int ℓ,
          (((Good.filter (fun xy => p ∈ P_c xy)).card : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      rw [ ← mul_assoc, Finset.mul_sum ]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := by
        have hp_pr := (Finset.mem_filter.mp hp).2
        exact Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      have hfg := hGood_p_ge ℓ hℓ p hp
      have hcomm : (K : ℝ) ^ 2 * (1 / C ℓ - β) = (1 / C ℓ - β) * (K : ℝ) ^ 2 := by ring
      rw [hcomm]
      exact mul_le_mul_of_nonneg_right hfg hlog_nn
    have hsum_ge2 : (σ_L - η) * (X : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc 1 L, (1 / C ℓ - β) * ∑ p ∈ P_int ℓ, Real.log (p : ℝ) := by
      have hterm_ge : ∀ ℓ ∈ Finset.Icc 1 L,
          (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * C ℓ) - δ_p - β) * (X : ℝ) ≤
            (1 / C ℓ - β) * ∑ p ∈ P_int ℓ, Real.log (p : ℝ) := by
        intro ℓ hℓ
        have hnonneg_c := hβ_lt_invC ℓ hℓ
        have hp_sum := hX_primes ℓ hℓ
        have hm1 := mul_le_mul_of_nonneg_left hp_sum hnonneg_c
        have hC_ge := hC_ge1 ℓ
        have hC_pos : 0 < C ℓ := zero_lt_one.trans_le hC_ge
        have hinvC_le1 : 1 / C ℓ ≤ 1 := div_le_one_of_le₀ hC_ge hC_pos.le
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have hll1_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
          have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
          nlinarith only [hℓ_ge1]
        have hinv_ll_le1 : 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) ≤ 1 :=
          div_le_one_of_le₀ hll1_ge1 (by positivity)
        have halg : (1 / C ℓ - β) * ((1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) - δ_p) * (X : ℝ)) -
            (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * C ℓ) - δ_p - β) * (X : ℝ) =
            ((1 - 1 / C ℓ) * δ_p + β * (1 - 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) + β * δ_p) * (X : ℝ) := by
          have hsplit_inv : 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * C ℓ) =
              (1 / C ℓ) * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) := by
            rw [one_div_mul_one_div, mul_comm]
          rw [hsplit_inv]
          ring
        have hdiff_nn : 0 ≤ ((1 - 1 / C ℓ) * δ_p + β * (1 - 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) + β * δ_p) * (X : ℝ) := by
          refine mul_nonneg ?_ hX_pos.le
          have t1 : 0 ≤ (1 - 1 / C ℓ) * δ_p := mul_nonneg (by linarith only [hinvC_le1]) hδp_pos.le
          have t2 : 0 ≤ β * (1 - 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) :=
            mul_nonneg hβ_pos.le (by linarith only [hinv_ll_le1])
          have t3 : 0 ≤ β * δ_p := mul_nonneg hβ_pos.le hδp_pos.le
          linarith only [t1, t2, t3]
        linarith only [hm1, halg, hdiff_nn]
      have hsum_t := Finset.sum_le_sum hterm_ge
      rw [← Finset.sum_mul] at hsum_t
      have hsum_simp : (∑ ℓ ∈ Finset.Icc 1 L, (1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * C ℓ) - δ_p - β)) =
          σ_L - (L : ℝ) * δ_p - (L : ℝ) * β := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have hcL : ((Finset.Icc 1 L).card : ℝ) = (L : ℝ) := by
          rw [Nat.card_Icc]; have : L + 1 - 1 = L := by omega
          rw [this]
        simp [σ_L, hcL]
      rw [hsum_simp] at hsum_t
      have hLδ_eq : (L : ℝ) * δ_p = η / 2 := by
        dsimp only [δ_p]; field_simp [hL_pos.ne']
      have hcoef : σ_L - η ≤ σ_L - (L : ℝ) * δ_p - (L : ℝ) * β := by
        linarith only [hLδ_eq, hLβ_le]
      exact (mul_le_mul_of_nonneg_right hcoef hX_pos.le).trans hsum_t
    exact (mul_le_mul_of_nonneg_left hsum_ge2 (by positivity)).trans hsum_ge1
  -- Extract maximizing pair `(x₀, y₀) ∈ Good`
  obtain ⟨xy₀, hxy₀_mem, hxy₀_max⟩ :=
    Finset.exists_max_image Good (fun xy => ∑ p ∈ P_c xy, Real.log (p : ℝ)) hGood_ne
  have hmax_nonneg : 0 ≤ ∑ p ∈ P_c xy₀, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p hp =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (hPall_sub (Finset.mem_filter.mp hp).1)).2.one_lt.le)
  have hGood_card_le : (Good.card : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : Good.card ≤ K ^ 2 := by omega
    exact_mod_cast this
  have hsum_le_max : (∑ xy ∈ Good, ∑ p ∈ P_c xy, Real.log (p : ℝ)) ≤
      (K : ℝ) ^ 2 * (∑ p ∈ P_c xy₀, Real.log (p : ℝ)) := by
    calc (∑ xy ∈ Good, ∑ p ∈ P_c xy, Real.log (p : ℝ))
        ≤ ∑ _ ∈ Good, (∑ p ∈ P_c xy₀, Real.log (p : ℝ)) := Finset.sum_le_sum hxy₀_max
      _ = (Good.card : ℝ) * (∑ p ∈ P_c xy₀, Real.log (p : ℝ)) := by simp
      _ ≤ (K : ℝ) ^ 2 * (∑ p ∈ P_c xy₀, Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hGood_card_le hmax_nonneg
  have hxy₀_log_ge : (σ_L - η) * (X : ℝ) ≤ ∑ p ∈ P_c xy₀, Real.log (p : ℝ) := by
    have hK2_pos : 0 < (K : ℝ) ^ 2 := sq_pos_of_pos hK_pos_r
    nlinarith only [hdouble_sum, hsum_le_max, hK2_pos]
  -- Apply `den_sub_mul_prod_cancel_dvd_lcm` to `(xy₀.1, xy₀.2)`
  have hxy₀_I : xy₀.1 ∈ I ∧ xy₀.2 ∈ I := Finset.mem_product.mp (Finset.mem_filter.mp hxy₀_mem).1
  have hxy₀_neq : d xy₀.1 ≠ d xy₀.2 := (Finset.mem_filter.mp hxy₀_mem).2
  have hx₀_sub : A_opt xy₀.1 ⊆ Finset.Icc 1 X :=
    (hA_sub xy₀.1).trans (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hxy₀_I.1).2)
  have hy₀_sub : A_opt xy₀.2 ⊆ Finset.Icc 1 X :=
    (hA_sub xy₀.2).trans (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hxy₀_I.2).2)
  let r₀ : ℚ := (∑ n ∈ A_opt xy₀.1, (1 : ℚ) / n) - (∑ n ∈ A_opt xy₀.2, (1 : ℚ) / n)
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0
    have heq_sum : (∑ n ∈ A_opt xy₀.1, (1 : ℚ) / n) = (∑ n ∈ A_opt xy₀.2, (1 : ℚ) / n) :=
      sub_eq_zero.mp h0
    apply hxy₀_neq
    dsimp only [d]
    rw [heq_sum]
  have hdvd_r₀ : r₀.den * (∏ p ∈ P_c xy₀, p) ∣ Nat.lcmUpto X :=
    den_sub_mul_prod_cancel_dvd_lcm hx₀_sub hy₀_sub
      ((Finset.filter_subset _ _).trans hPall_sub)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hprod_pos₀ : 0 < ∏ p ∈ P_c xy₀, p :=
    Finset.prod_pos fun p hp =>
      (Finset.mem_filter.mp (hPall_sub (Finset.mem_filter.mp hp).1)).2.pos
  have hlog_den_le : Real.log (r₀.den : ℝ) + ∑ p ∈ P_c xy₀, Real.log (p : ℝ) ≤ Chebyshev.psi (X : ℝ) := by
    have hle_n := Nat.le_of_dvd (Nat.lcmUpto_pos X) hdvd_r₀
    have hlog_in := Real.log_le_log (Nat.cast_pos.mpr (mul_pos r₀.pos hprod_pos₀)) (Nat.cast_le.mpr hle_n)
    have hlog_pr : Real.log ((∏ p ∈ P_c xy₀, p : ℕ) : ℝ) = ∑ p ∈ P_c xy₀, Real.log (p : ℝ) := by
      push_cast
      exact Real.log_prod fun p hp =>
        Nat.cast_ne_zero.mpr (Finset.mem_filter.mp (hPall_sub (Finset.mem_filter.mp hp).1)).2.ne_zero
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr r₀.pos.ne') (Nat.cast_ne_zero.mpr hprod_pos₀.ne'),
      hlog_pr, ← Chebyshev.psi_eq_log_lcmUpto] at hlog_in
    exact hlog_in
  -- Lower bound `Real.log (r₀.den : ℝ)` from `|r₀| ≤ d xy₀.1 + d xy₀.2 ≤ 2 * exp (-(c - ε_c) * M)`
  have hr₀_upper : (1 : ℝ) / (r₀.den : ℝ) ≤ 2 * Real.exp (-(c - ε_c) * (1 - α) * (X : ℝ)) := by
    have hinv := abs_rat_ge_inv_den hr₀_ne
    have htri : |(r₀ : ℝ)| ≤ d xy₀.1 + d xy₀.2 := by
      have heq : (r₀ : ℝ) = (1 - ((∑ n ∈ A_opt xy₀.2, (1 : ℚ) / n : ℚ) : ℝ)) -
          (1 - ((∑ n ∈ A_opt xy₀.1, (1 : ℚ) / n : ℚ) : ℝ)) := by
        dsimp only [r₀]; push_cast; ring
      rw [heq]
      have hab := abs_sub (1 - ((∑ n ∈ A_opt xy₀.2, (1 : ℚ) / n : ℚ) : ℝ))
        (1 - ((∑ n ∈ A_opt xy₀.1, (1 : ℚ) / n : ℚ) : ℝ))
      dsimp only [d]; linarith only [hab]
    have hce_pos : 0 ≤ c - ε_c := by linarith only [hεc_le_half, hc_pos]
    have hx_le : d xy₀.1 ≤ Real.exp (-(c - ε_c) * (1 - α) * (X : ℝ)) := by
      refine ((hd_bounds_I xy₀.1 hxy₀_I.1).2).trans (Real.exp_le_exp.mpr ?_)
      have hxM : (1 - α) * (X : ℝ) ≤ (xy₀.1 : ℝ) :=
        hM_ge_1mα.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hxy₀_I.1).1)
      nlinarith only [hxM, hce_pos]
    have hy_le : d xy₀.2 ≤ Real.exp (-(c - ε_c) * (1 - α) * (X : ℝ)) := by
      refine ((hd_bounds_I xy₀.2 hxy₀_I.2).2).trans (Real.exp_le_exp.mpr ?_)
      have hyM : (1 - α) * (X : ℝ) ≤ (xy₀.2 : ℝ) :=
        hM_ge_1mα.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hxy₀_I.2).1)
      nlinarith only [hyM, hce_pos]
    linarith only [hinv, htri, hx_le, hy_le]
  have hlog_den_ge : (c - ε_c) * (1 - α) * (X : ℝ) - Real.log 2 ≤ Real.log (r₀.den : ℝ) := by
    have hden_pos : (0 : ℝ) < (r₀.den : ℝ) := Nat.cast_pos.mpr r₀.pos
    have h1 : 1 ≤ (2 * Real.exp (-(c - ε_c) * (1 - α) * (X : ℝ))) * (r₀.den : ℝ) := by
      rwa [div_le_iff₀ hden_pos] at hr₀_upper
    have hlog1 := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul (by positivity) hden_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
    linarith only [hlog1]
  -- Contradiction on `X`:
  have hupper_den : Real.log (r₀.den : ℝ) ≤ (c - 6 * η) * (X : ℝ) := by
    have hη_def : 1 - σ_L = c - 8 * η := by dsimp only [η]; ring
    nlinarith only [hlog_den_le, hxy₀_log_ge, hX_psi, hη_def, hX_pos]
  have hlower_den : (c - 3 * η) * (X : ℝ) ≤ Real.log (r₀.den : ℝ) := by
    have hcoef_ge : c - 2 * η ≤ (c - ε_c) * (1 - α) := by
      have h1 : (c - ε_c) * (1 - α) = c - c * α - ε_c + ε_c * α := by ring
      have h2 : 0 ≤ ε_c * α := mul_nonneg hεc_pos.le hα_pos.le
      linarith only [h1, h2, hcα_le, hεc_le_η, hη_pos]
    have hmul_X : (c - 2 * η) * (X : ℝ) ≤ (c - ε_c) * (1 - α) * (X : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_ge hX_pos.le
    linarith only [hlog_den_ge, hmul_X, hlog2_le]
  nlinarith only [hupper_den, hlower_den, hη_pos, hX_pos]

/-- Explicit Evaluation of Will Sawin's Collision Bound at `L = 5`: any constant `c > 0` satisfying
the two-sided exponential approximation obeys `c ≤ 111 / 160` (`= 0.69375 < 1`). -/
lemma sawin_constant_le_111_div_160
    (hpnt : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (1 - ε) * x ≤ Chebyshev.theta x ∧ Chebyshev.psi x ≤ (1 + ε) * x)
    (hprime_int : ∀ {a b η : ℝ}, 0 ≤ a → a < b → 0 < η → ∀ᶠ X : ℝ in atTop,
      ((b - a) - η) * X ≤ ∑ p ∈ (Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    {c : ℝ} (hc_pos : 0 < c)
    (h_approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ∧
      (∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
        |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ)))) :
    c ≤ 111 / 160 := by
  have h5 := sawin_collision_series_cap hpnt hprime_int hc_pos h_approx 5 (by decide)
  have hI5 : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [hI5] at h5
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton] at h5
  rw [card_distinct_sums_eq_two_pow (by decide : 1 ≤ 5),
    card_distinct_sums_eq_two_pow (by decide : 2 ≤ 5),
    card_distinct_sums_eq_two_pow (by decide : 3 ≤ 5),
    card_distinct_sums_eq_two_pow (by decide : 4 ≤ 5),
    card_distinct_sums_eq_two_pow (by decide : 5 ≤ 5)] at h5
  norm_num at h5
  exact h5

lemma exp_neg_mul_lt_inv_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-a * (N : ℝ)) < (1 : ℝ) / (N : ℝ) := by
  filter_upwards [eventually_ge_atTop (⌈(4 / a) ^ 2⌉₊ + 2)] with N hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hu_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hu_sq : (√(N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hu_gt : 4 / a < √(N : ℝ) := by
    have hN_gt : (4 / a) ^ 2 < (N : ℝ) := by
      calc (4 / a) ^ 2 ≤ (⌈(4 / a) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        _ < (N : ℝ) := by exact_mod_cast (by omega : ⌈(4 / a) ^ 2⌉₊ < N)
    by_contra! hle
    have hsq : (√(N : ℝ)) ^ 2 ≤ (4 / a) ^ 2 := pow_le_pow_left₀ hu_pos.le hle 2
    linarith [hu_sq, hN_gt]
  have hlog_lt : Real.log (N : ℝ) < a * (N : ℝ) := by
    have hlu : Real.log (√(N : ℝ)) ≤ √(N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hlogN : Real.log (N : ℝ) = 2 * Real.log (√(N : ℝ)) := by
      conv_lhs => rw [← hu_sq]
      rw [Real.log_pow]; push_cast; ring
    have hau : 4 < a * √(N : ℝ) := by rwa [div_lt_iff₀ ha, mul_comm] at hu_gt
    calc Real.log (N : ℝ) ≤ 2 * √(N : ℝ) := by linarith
      _ < 4 * √(N : ℝ) := by linarith [hu_pos]
      _ < (a * √(N : ℝ)) * √(N : ℝ) := mul_lt_mul_of_pos_right hau hu_pos
      _ = a * (N : ℝ) := by rw [mul_assoc, ← sq, hu_sq]
  have hinv_eq : (1 : ℝ) / (N : ℝ) = Real.exp (-Real.log (N : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hN_pos, one_div]
  rw [hinv_eq]
  exact Real.exp_lt_exp.mpr (by linarith)

/- ### Hypotheses `H1` and `H2` & Lossless Equivalence -/

theorem unconditional_sawin_five_sixths_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop,
      ∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(5 / 6 + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| :=
  sawin_five_sixths_frequently pnt_theta_and_psi_eventually prime_log_sum_Ioc_eventually hε

theorem unconditional_sawin_collision_cap {c : ℝ} (hc_pos : 0 < c)
    (h_approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ∧
      (∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
        |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ))))
    (L : ℕ) (hL : 1 ≤ L) :
    c ≤ 1 - ∑ ℓ ∈ Finset.Icc 1 L,
      1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) *
        (((Finset.Icc 1 ℓ).powerset.image (fun B : Finset ℕ => ∑ j ∈ B, (1 : ℚ) / j)).card : ℝ)) :=
  sawin_collision_series_cap pnt_theta_and_psi_eventually prime_log_sum_Ioc_eventually hc_pos h_approx L hL

theorem unconditional_sawin_constant_le_111_div_160 {c : ℝ} (hc_pos : 0 < c)
    (h_approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ∧
      (∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
        |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ)))) :
    c ≤ 111 / 160 :=
  sawin_constant_le_111_div_160 pnt_theta_and_psi_eventually prime_log_sum_Ioc_eventually hc_pos h_approx


def H1 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A ⊆ Finset.Icc 1 N, (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) ∧
      |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-c₀ * (N : ℝ))

def H2 : Prop :=
  ∀ b ε : ℝ, 0 < b → 0 < ε →
    (∃ᶠ M : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 M,
      (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
        Real.exp (-b * (M : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) →
    (∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
      (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
        Real.exp (-(b + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|)

lemma main_from_pillars
    (hpnt : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (1 - ε) * x ≤ Chebyshev.theta x ∧ Chebyshev.psi x ≤ (1 + ε) * x)
    (hprime_int : ∀ {a b η : ℝ}, 0 ≤ a → a < b → 0 < η → ∀ᶠ X : ℝ in atTop,
      ((b - a) - η) * X ≤ ∑ p ∈ (Finset.Ioc ⌊a * X⌋₊ ⌊b * X⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    (hkovac_iff : ∀ (N : ℕ) (B : ℝ),
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        B ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ↔
      (∀ A ⊆ Finset.Icc 1 N, (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
        B ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|)) :
    H1 → H2 → OMA.R_Erdos311_erdos_311_R1.H2 := by
  intro h1 h2
  obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ := h1
  let S_up : Set ℝ := {b : ℝ | 0 < b ∧ ∃ᶠ M : ℕ in atTop,
    ∀ A ⊆ Finset.Icc 1 M, (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
      Real.exp (-b * (M : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|}
  have hS_ne : S_up.Nonempty := by
    refine ⟨9 / 10, by norm_num, ?_⟩
    have hf := sawin_five_sixths_frequently hpnt hprime_int (ε := (1 / 15 : ℝ)) (by norm_num)
    refine hf.mono fun M hM A hA huf => ?_
    have heq : -(5 / 6 + (1 / 15 : ℝ)) = -(9 / 10 : ℝ) := by norm_num
    rw [← heq]
    exact hM A hA (huf A Finset.Subset.rfl)
  have hS_bdd_c0 : ∀ b ∈ S_up, c₀ ≤ b := by
    intro b ⟨_, hb_freq⟩
    by_contra! hlt
    have hev_bad : ∀ᶠ M : ℕ in atTop, ¬ (∀ A ⊆ Finset.Icc 1 M,
        (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
          Real.exp (-b * (M : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) := by
      filter_upwards [hc₀_ev, eventually_ge_atTop 1] with M ⟨A, hA, huf, hle⟩ hM1
      push_neg
      refine ⟨A, hA, huf, hle.trans_lt ?_⟩
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      exact Real.exp_lt_exp.mpr (by nlinarith)
    exact hb_freq hev_bad
  have hS_bdd : BddBelow S_up := ⟨c₀, hS_bdd_c0⟩
  let c : ℝ := sInf S_up
  have hc_ge_c0 : c₀ ≤ c := le_csInf hS_ne hS_bdd_c0
  have hc_pos : 0 < c := hc₀_pos.trans_le hc_ge_c0
  have h_approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ∧
      (∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
        |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ))) := by
    intro ε hε
    -- Universal half via `csInf` + `H2` + Kovač equivalence
    obtain ⟨b, hb_mem, hb_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : c < c + ε / 2)
    have hev_univ_uf := h2 b (ε / 2) hb_mem.1 (half_pos hε) hb_mem.2
    have hev_univ : ∀ᶠ N : ℕ in atTop,
        ∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
          Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| := by
      filter_upwards [hev_univ_uf] with N hN
      rw [hkovac_iff]
      intro A hA huf
      have hexp_le : Real.exp (-(c + ε) * (N : ℝ)) ≤ Real.exp (-(b + ε / 2) * (N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      exact hexp_le.trans (hN A hA huf)
    -- Existential half via `c - ε' ∉ S_up`
    let ε' : ℝ := min ε (c / 2)
    have hε'_pos : 0 < ε' := lt_min hε (half_pos hc_pos)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hc_sub_pos : 0 < c - ε' := by
      have : ε' ≤ c / 2 := min_le_right _ _
      linarith
    have hnot_mem : c - ε' ∉ S_up := notMem_of_lt_csInf (by linarith : c - ε' < c) hS_bdd
    have hnot_freq : ¬ (∃ᶠ M : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 M,
        (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
          Real.exp (-(c - ε') * (M : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) :=
      fun hf => hnot_mem ⟨hc_sub_pos, hf⟩
    rw [Filter.not_frequently] at hnot_freq
    have hev_exist : ∀ᶠ N : ℕ in atTop,
        ∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
          |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ)) := by
      filter_upwards [hnot_freq] with N hN
      push_neg at hN
      obtain ⟨A, hA, huf, hlt⟩ := hN
      refine ⟨A, hA, huf A Finset.Subset.rfl, hlt.le.trans ?_⟩
      refine Real.exp_le_exp.mpr ?_
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    exact hev_univ.and hev_exist
  -- Discharge `c < 1` via Will Sawin's Collision-Series Bound (`c ≤ 111 / 160`)
  have hc_le_cap : c ≤ 111 / 160 :=
    sawin_constant_le_111_div_160 hpnt hprime_int hc_pos h_approx
  exact ⟨c, ⟨hc_pos, by linarith⟩, h_approx⟩

lemma forward_from_kovac
    (hkovac_lb : ∀ {N : ℕ} {A S : Finset ℕ}, A ⊆ Finset.Icc 1 N → S ⊆ A →
      (∑ n ∈ S, (1 : ℚ) / n) = 1 → (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
      (1 : ℝ) / (N : ℝ) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) :
    OMA.R_Erdos311_erdos_311_R1.H2 → H1 ∧ H2 := by
  rintro ⟨c, ⟨hc_pos, _⟩, hc_ev⟩
  constructor
  · -- Prove `H1` with `c₀ := c / 2`
    refine ⟨c / 2, half_pos hc_pos, ?_⟩
    filter_upwards [hc_ev (c / 2) (half_pos hc_pos),
      exp_neg_mul_lt_inv_eventually (half_pos hc_pos)] with N ⟨_, A, hA, hne, hle⟩ hexp_lt
    have heq_exp : -(c - c / 2) * (N : ℝ) = -(c / 2) * (N : ℝ) := by ring
    rw [heq_exp] at hle
    refine ⟨A, hA, ?_, hle⟩
    intro S hSA hS1
    have hinv_le := hkovac_lb hA hSA hS1 hne
    linarith
  · -- Prove `H2`
    intro b ε _ hε hfreq
    have hc_le_b : c ≤ b := by
      by_contra! hlt
      let δ : ℝ := (c - b) / 2
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      have hc_sub_pos : 0 < c - δ := by dsimp only [δ]; linarith
      have hev_contra : ∀ᶠ M : ℕ in atTop, ¬ (∀ A ⊆ Finset.Icc 1 M,
          (∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1) →
            Real.exp (-b * (M : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) := by
        filter_upwards [hc_ev δ hδ_pos, exp_neg_mul_lt_inv_eventually hc_sub_pos,
          eventually_ge_atTop 1] with M ⟨_, A, hA, hne, hle⟩ hexp_lt hM1
        push_neg
        have huf : ∀ S ⊆ A, (∑ n ∈ S, (1 : ℚ) / n) ≠ 1 := by
          intro S hSA hS1
          have hinv_le := hkovac_lb hA hSA hS1 hne
          linarith
        refine ⟨A, hA, huf, hle.trans_lt ?_⟩
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
        have hlt_exp : -(c - δ) < -b := by dsimp only [δ]; linarith
        exact Real.exp_lt_exp.mpr (by nlinarith)
      exact hfreq hev_contra
    filter_upwards [hc_ev ε hε] with N ⟨hlo, _⟩ A hA huf
    have hexp_le : Real.exp (-(b + ε) * (N : ℝ)) ≤ Real.exp (-(c + ε) * (N : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    exact hexp_le.trans (hlo A hA (huf A Finset.Subset.rfl))

theorem main : H1 → H2 → OMA.R_Erdos311_erdos_311_R1.H2 :=
  main_from_pillars pnt_theta_and_psi_eventually prime_log_sum_Ioc_eventually kovac_unit_free_min_iff

theorem lossless_equivalence : OMA.R_Erdos311_erdos_311_R1.H2 ↔ (H1 ∧ H2) :=
  ⟨forward_from_kovac kovac_lower_bound_of_has_unit_subset, fun ⟨h1, h2⟩ => main h1 h2⟩

end OMA.R_Erdos311_erdos_311_R1_H2_R1
