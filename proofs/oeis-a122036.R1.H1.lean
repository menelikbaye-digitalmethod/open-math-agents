import OMAReductions.R_oeis_a122036_R1
import Mathlib

open Finset

theorem g (p e : ℕ) (hp : p.Prime) : (p - 1) * ∑ d ∈ (p ^ e).divisors, d + 1 = p * p ^ e := by
  rw [Nat.sum_divisors_prime_pow hp]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [Nat.add_sub_cancel]
  induction e with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, add_right_comm, ih]; ring

theorem OMA.solution : OMA.R_oeis_a122036_R1.H1 := by
  intro n ho hc
  have h0 : n ≠ 0 := by rintro rfl; simp at ho
  have hσ := ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization
    (ArithmeticFunction.sigma 1) h0
  have hN := Nat.prod_factorization_pow_eq_self h0
  simp only [ArithmeticFunction.sigma_one_apply, Finsupp.prod, Nat.support_factorization] at hσ hN
  have H : ∀ p ∈ n.primeFactors, 3 ≤ p ∧ p % 2 = 1 ∧
      (p - 1) * ∑ d ∈ (p ^ n.factorization p).divisors, d + 1 = p * p ^ n.factorization p := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have := Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    exact ⟨by have := pp.two_le; omega, this, g p _ pp⟩
  have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  suffices ∑ d ∈ n.divisors, d < 2 * n by omega
  rw [hσ]
  conv_rhs => rw [← hN]
  interval_cases hk : n.primeFactors.card
  · simp [card_eq_zero.1 hk]
  · obtain ⟨p, hp⟩ := card_eq_one.1 hk
    simp only [hp, mem_singleton, forall_eq, prod_singleton] at H ⊢
    obtain ⟨h3, -, h⟩ := H
    generalize ∑ d ∈ (p ^ n.factorization p).divisors, d = s at *
    generalize p ^ n.factorization p = P at *
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
    simp at h
    nlinarith
  · obtain ⟨p, q, hpq, hp⟩ := card_eq_two.1 hk
    simp only [hp, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, prod_pair hpq] at H ⊢
    obtain ⟨⟨a3, ao, ha⟩, b3, bo, hb⟩ := H
    have h5 : 5 ≤ p ∨ 5 ≤ q := by omega
    generalize ∑ d ∈ (p ^ n.factorization p).divisors, d = s at *
    generalize ∑ d ∈ (q ^ n.factorization q).divisors, d = t at *
    generalize p ^ n.factorization p = P at *
    generalize q ^ n.factorization q = Q at *
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
    simp at ha hb
    have h3 : (a + 1) * (b + 1) ≤ 2 * (a * b) := by rcases h5 with h | h <;> nlinarith
    have := Nat.mul_lt_mul'' (show a * s < (a + 1) * P by omega) (show b * t < (b + 1) * Q by omega)
    refine Nat.lt_of_mul_lt_mul_left (a := a * b) ?_
    calc a * b * (s * t) = a * s * (b * t) := by ring
      _ < (a + 1) * (b + 1) * (P * Q) := by linarith
      _ ≤ _ := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
