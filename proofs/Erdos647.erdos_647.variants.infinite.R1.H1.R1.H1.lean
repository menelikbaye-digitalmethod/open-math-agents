import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1
import Mathlib

/-!
# Erdos647.erdos_647.variants.infinite.R1.H1.R1.H1: multiply the two divisor-count contributions

d(m) = ∏ (e_p + 1) over the prime factors of m. Split the product at B and bound e + 1 ≤ 2^e for the
large primes, so d(m) ≤ ∏_{p ≤ B} (e_p + 1) · 2^(∑_{p > B} e_p). For m = 0 there are no divisors.
-/

lemma E647_bound (m B : ℕ) :
    m.divisors.card ≤ (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
      2 ^ (∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [Nat.card_divisors (by omega),
    ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ B)]
  apply Nat.mul_le_mul_left
  rw [← Finset.prod_pow_eq_pow_sum]
  have e : m.primeFactors.filter (fun p => ¬ p ≤ B) = m.primeFactors.filter (B < ·) :=
    Finset.filter_congr (fun p _ => not_le)
  rw [e]
  apply Finset.prod_le_prod'
  intro p _
  exact Nat.lt_two_pow_self

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro h K
  obtain ⟨t, hKt, hp, hj⟩ := h K
  refine ⟨t, hKt, hp, fun j hj0 hjK hjS => ?_⟩
  obtain ⟨B, hB⟩ := hj j hj0 hjK hjS
  exact le_trans (E647_bound _ B) hB
