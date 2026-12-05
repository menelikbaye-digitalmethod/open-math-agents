import OMAReductions.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1_H4_R1
import Mathlib

/-! The sum of proper divisors is computed from `σ` (multiplicative, `σ(p^i) = 1 + ⋯ + p^i`);
both identities `pq = 1 + k(p + q)` and `p²q = 1 + k(p + p² + q + pq)` are polynomial. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

open HyperperfectNumber ArithmeticFunction

lemma OMA.Hyper.sigma_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a : ℕ) :
    ∑ d ∈ (p ^ a * q).divisors, d = (∑ i ∈ Finset.range (a + 1), p ^ i) * (1 + q) := by
  have hc : Nat.Coprime (p ^ a) q :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hq).2 hpq)
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc,
    sigma_one_apply_prime_pow hp]
  rw [sigma_one_apply, hq.sum_divisors]
  ring

lemma OMA.Hyper.proper {n s : ℕ} (h : ∑ d ∈ n.divisors, d = s) :
    ∑ d ∈ n.properDivisors, d = s - n := by
  rw [← h, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]

theorem OMA.solution :
    OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1_H4_R1.H1 := by
  intro k hk h
  rcases h with ⟨d, e, hde, hprod, hp, hq⟩ | ⟨⟨j, rfl⟩, hp, hq⟩
  · refine ⟨(k + d) ^ 1 * (k + e), by omega, ?_, ?_⟩
    · have := hp.two_le; have := hq.two_le; nlinarith
    · have hs := OMA.Hyper.proper (OMA.Hyper.sigma_pq hp hq (by omega) 1)
      rw [hs]
      have e1 : (∑ i ∈ Finset.range (1 + 1), (k + d) ^ i) * (1 + (k + e)) =
          (k + d) ^ 1 * (k + e) + (1 + (k + d) + (k + e)) := by
        simp [Finset.sum_range_succ]; ring
      rw [e1, Nat.add_sub_cancel_left,
        show 1 + (k + d) + (k + e) - 1 = (k + d) + (k + e) by omega]
      simp only [pow_one]
      zify at hprod ⊢
      linear_combination hprod
  · have hp' : (3 * (2 * j + 1) + 1) / 2 = 3 * j + 2 := by omega
    have hq' : 3 * (2 * j + 1) + 4 = 6 * j + 7 := by ring
    rw [hp'] at hp; rw [hq'] at hq
    refine ⟨(3 * j + 2) ^ 2 * (6 * j + 7), by omega, by nlinarith, ?_⟩
    have hs := OMA.Hyper.proper (OMA.Hyper.sigma_pq hp hq (by omega) 2)
    rw [hs]
    have e1 : (∑ i ∈ Finset.range (2 + 1), (3 * j + 2) ^ i) * (1 + (6 * j + 7)) =
        (3 * j + 2) ^ 2 * (6 * j + 7) + (1 + (3 * j + 2) + (3 * j + 2) ^ 2 + (6 * j + 7) +
          (3 * j + 2) * (6 * j + 7)) := by
      simp [Finset.sum_range_succ]; ring
    rw [e1, Nat.add_sub_cancel_left,
      show 1 + (3 * j + 2) + (3 * j + 2) ^ 2 + (6 * j + 7) + (3 * j + 2) * (6 * j + 7) - 1 =
        (3 * j + 2) + (3 * j + 2) ^ 2 + (6 * j + 7) + (3 * j + 2) * (6 * j + 7) by omega]
    ring
