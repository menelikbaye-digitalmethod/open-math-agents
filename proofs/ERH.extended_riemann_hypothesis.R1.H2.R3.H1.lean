import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R3
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! The ideal-counting estimate gives absolute convergence for Re(s) > 1.
The first Dirichlet coefficient is one, so ζ_K tends to one along the
positive real axis and is eventually nonzero at the specified centers.

The coefficient-counting argument is adapted from the Euler half-plane
lemmas in ERH.extended_riemann_hypothesis.R1.H2.R2.H1.
-/

-- Credit: @csjune
namespace OMA.DyadicDedekindEuler

open Complex Filter NumberField
open scoped NumberField Topology

noncomputable abbrev coeff (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem coeff_mean (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (coeff K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, coeff]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem summable (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (coeff K n : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (coeff K n : ℝ))
    (r := 1) (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using coeff_mean K))
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  simpa only [ofReal_natCast] using h

theorem abscissa_le_one (K : Type*) [Field K] [NumberField K] :
    LSeries.abscissaOfAbsConv (fun n => (coeff K n : ℂ)) ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun x hx => summable K (s := x) hx)

theorem analytic (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (dedekindZeta K) s :=
  LSeries_analyticOnNhd _ s ((abscissa_le_one K).trans_lt (EReal.coe_lt_coe_iff.mpr hs))

theorem coeff_one (K : Type*) [Field K] [NumberField K] : coeff K 1 = 1 := by
  simp [coeff, Ideal.absNorm_eq_one_iff]

/-- The ideal of norm one is the unit ideal, so the real zeta values tend to one. -/
theorem dyadic_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun m : ℕ => dedekindZeta K ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)) atTop (𝓝 1) := by
  have limit := LSeries.tendsto_atTop (f := fun n => (coeff K n : ℂ))
    ((abscissa_le_one K).trans_lt (EReal.coe_lt_top _))
  have real_limit : Tendsto (fun x : ℝ => dedekindZeta K x) atTop (𝓝 1) := by
    rw [coeff_one K, Nat.cast_one] at limit
    exact limit
  apply real_limit.comp
  exact tendsto_atTop_add_const_left atTop 2
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

theorem euler_input (K : Type*) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (fun z => (z - 1) * dedekindZeta K z) {z : ℂ | 1 < z.re} ∧
    ∀ᶠ m : ℕ in atTop, let A := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
      (A - 1) * dedekindZeta K A ≠ 0 := by
  constructor
  · intro z hz
    exact (analyticAt_id.sub analyticAt_const).mul (analytic K hz)
  · filter_upwards [(dyadic_limit K).eventually_ne (by norm_num : (1 : ℂ) ≠ 0)] with m nz
    apply mul_ne_zero _ nz
    apply sub_ne_zero.mpr
    intro eq
    have re := congrArg Complex.re eq
    change (2 : ℝ) + (2 : ℝ) ^ m = 1 at re
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]

end OMA.DyadicDedekindEuler

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3.H1 := by
  intro K _ _
  exact OMA.DyadicDedekindEuler.euler_input K
