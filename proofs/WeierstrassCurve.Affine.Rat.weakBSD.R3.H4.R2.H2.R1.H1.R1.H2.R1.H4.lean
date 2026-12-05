import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Compare with the Dirichlet series of the divisor count at `2`. -/

open LSeries

theorem OMA.divisor_bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hb : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k)
    (n : ℕ) (hn0 : n ≠ 0) :
    |(f n : ℝ)| ≤ (n.divisorsAntidiagonal.card : ℝ) * n := by
  have hcard : (n.divisorsAntidiagonal.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [← Nat.map_div_right_divisors, Finset.card_map, Nat.card_divisors hn0, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have h : (n : ℝ) = ((n.factorization.prod fun p k => p ^ k : ℕ) : ℝ) := by
      rw [Nat.factorization_prod_pow_eq_self hn0]
    rw [h, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    simp only [Nat.cast_pow]
  rw [hcard, hn', ← Finset.prod_mul_distrib,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn0,
    Finsupp.prod, Nat.support_factorization, Int.cast_prod, Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun p hp => hb p _ (Nat.prime_of_mem_primeFactors hp))

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H4 := by
  intro f hf hb
  let c := LSeries.convolution (1 : ℕ → ℂ) 1
  have hconst : LSeriesSummable (1 : ℕ → ℂ) 2 :=
    LSeriesSummable_one_iff.mpr (by norm_num)
  have hc : Summable (LSeries.term c 2) := hconst.convolution hconst
  refine Summable.of_norm (hc.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcard : c n = (n.divisorsAntidiagonal.card : ℂ) := by
    simp [c, LSeries.convolution_def]
  have hbd := OMA.divisor_bound f hf hb n hn
  simp only [LSeries.norm_term_eq, hn, if_false, hcard, Complex.norm_natCast,
    Complex.norm_intCast]
  have h3 : (n : ℝ) ^ (3 : ℂ).re = (n : ℝ) ^ 2 * n := by
    rw [show (3 : ℂ).re = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h2 : (n : ℝ) ^ (2 : ℂ).re = (n : ℝ) ^ 2 := by
    rw [show (2 : ℂ).re = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3, h2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc |(f n : ℝ)| * (n : ℝ) ^ 2
      ≤ ((n.divisorsAntidiagonal.card : ℝ) * n) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hbd (by positivity)
    _ = (n.divisorsAntidiagonal.card : ℝ) * ((n : ℝ) ^ 2 * n) := by ring
