import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1
import Mathlib

/-! Multiply the prime-power bounds over the factorization. -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H3 := by
  intro f hf hb n hn
  have hn0 : n ≠ 0 := hn.ne'
  have hcard : (n.divisorsAntidiagonal.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [← Nat.map_div_right_divisors, Finset.card_map, Nat.card_divisors hn0, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  have hpow : ∀ p k : ℕ, Real.sqrt ((p : ℝ) ^ k) = Real.sqrt p ^ k := by
    intro p k
    rw [show ((p : ℝ)) ^ k = (Real.sqrt p ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
    exact Real.sqrt_sq (by positivity)
  have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) =
      ∏ p ∈ n.primeFactors, Real.sqrt p ^ n.factorization p := by
    have hn' : (n : ℝ) = ((n.factorization.prod fun p k => p ^ k : ℕ) : ℝ) := by
      rw [Nat.factorization_prod_pow_eq_self hn0]
    rw [← Real.sqrt_eq_rpow, hn', Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      Real.sqrt_prod _ (fun i _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [Nat.cast_pow, hpow]
  rw [hcard, hsqrt, ← Finset.prod_mul_distrib,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn0,
    Finsupp.prod, Nat.support_factorization, Int.cast_prod, Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun p hp => hb p _ (Nat.prime_of_mem_primeFactors hp))
