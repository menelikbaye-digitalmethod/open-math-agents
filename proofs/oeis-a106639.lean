import OMAStatements.S_oeis_a106639
import Mathlib

/-!
Proof of Greathouse's claim.

For a prime `p ≥ 5`, `24 ∣ p^2 - 1 = (p-1)(p+1)`; writing `(p-1)(p+1) = 24 m`,
`Ω((p-1) p (p+1)) = 1 + Ω(24) + Ω(m) = 5 + Ω(m)`. So fewer than 7 prime factors means
`Ω(m) ≤ 1`, i.e. `m = 1` (then `p = 5`) or `m = q` prime. In the latter case `q` divides
`p - 1` or `p + 1`, and the cofactor equation `s (p ± 1) = 24` bounds `p ≤ 25`; among the
primes `5 < p ≤ 25` only `7, 11, 13` give a prime `m = (p^2-1)/24` (`2, 5, 7`), while
`17, 19, 23` give `12, 15, 22`. Conversely `2, 3, 5, 7, 11, 13` have `Ω = 2, 4, 5, 6, 6, 6`.
-/

namespace OMA.A106639Proof

open ArithmeticFunction OMA.S_oeis_a106639

theorem om24 (m : ℕ) (hm : m ≠ 0) : cardFactors (24 * m) = 4 + cardFactors m := by
  rw [cardFactors_mul (by norm_num) hm]
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

theorem dvd24 (p : ℕ) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) : 24 ∣ (p - 1) * (p + 1) := by
  have hp1 : 1 ≤ p := by omega
  apply Nat.dvd_of_mod_eq_zero
  have hr : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have e1 : (p - 1) % 24 = (p % 24 + 23) % 24 := by omega
  have e2 : (p + 1) % 24 = (p % 24 + 1) % 24 := by omega
  rw [Nat.mul_mod, e1, e2]
  have h2' : p % 24 % 2 = 1 := by omega
  have h3' : p % 24 % 3 ≠ 0 := by omega
  generalize p % 24 = r at hr h2' h3'
  interval_cases r <;> simp_all

theorem fwd (p : ℕ) (hp : p.Prime) (h : cardFactors ((p - 1) * p * (p + 1)) < 7) :
    p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hp2 := hp.two_le
  by_cases hsmall : p = 2 ∨ p = 3
  · omega
  push_neg at hsmall
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
    omega
  obtain ⟨m, hm⟩ := dvd24 p hodd h3
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : (p - 1) * (p + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    omega
  have hΩ : cardFactors ((p - 1) * p * (p + 1)) = 5 + cardFactors m := by
    rw [show (p - 1) * p * (p + 1) = ((p - 1) * (p + 1)) * p by ring, hm,
      cardFactors_mul (Nat.mul_ne_zero (by norm_num) hm0) hp.ne_zero, om24 m hm0,
      cardFactors_apply_prime hp]
    ring
  rw [hΩ] at h
  have hle : cardFactors m ≤ 1 := by omega
  rcases Nat.lt_or_ge (cardFactors m) 1 with h0 | h1
  · -- m = 1
    have hm1 : m = 1 :=
      (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega)).resolve_left hm0
    subst hm1
    by_contra hc
    have h6 : 6 ≤ p := by omega
    have := Nat.mul_le_mul (show 5 ≤ p - 1 by omega) (show 7 ≤ p + 1 by omega)
    omega
  · have hq : m.Prime := cardFactors_eq_one_iff_prime.mp (by omega)
    have hdvd : m ∣ (p - 1) * (p + 1) := ⟨24, by rw [hm]; ring⟩
    have n23 : p ≠ 23 := by
      rintro rfl
      have hm22 : m = 22 := by omega
      rw [hm22] at hq
      norm_num at hq
    have n25 : p ≠ 25 := by
      rintro rfl
      have hm26 : m = 26 := by omega
      rw [hm26] at hq
      norm_num at hq
    have hdiv : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with ⟨s, hs⟩ | ⟨s, hs⟩
    · have e : m * (s * (p + 1)) = m * 24 := by
        rw [← mul_assoc, ← hs, hm]; ring
      have e' : s * (p + 1) = 24 := Nat.eq_of_mul_eq_mul_left hq.pos e
      have hd : p + 1 ∣ 24 := ⟨s, by rw [← e']; ring⟩
      have hmem : p + 1 ∈ Nat.divisors 24 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
      rw [hdiv] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · have e : m * (s * (p - 1)) = m * 24 := by
        rw [← mul_assoc, ← hs, mul_comm (p + 1), hm]; ring
      have e' : s * (p - 1) = 24 := Nat.eq_of_mul_eq_mul_left hq.pos e
      have hd : p - 1 ∣ 24 := ⟨s, by rw [← e']; ring⟩
      have hmem : p - 1 ∈ Nat.divisors 24 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
      rw [hdiv] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

theorem bwd (p : ℕ) (h : p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ)) :
    distinguished p ∧ cardFactors ((p - 1) * p * (p + 1)) < 7 := by
  have key : p.Prime ∧ cardFactors ((p - 1) * p * (p + 1)) ≤ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨Nat.prime_two, ?_⟩
      rw [show (2 - 1) * 2 * (2 + 1) = 2 * 3 by norm_num,
        cardFactors_mul (by norm_num) (by norm_num), cardFactors_apply_prime Nat.prime_two,
        cardFactors_apply_prime Nat.prime_three]
      try norm_num
    · refine ⟨Nat.prime_three, ?_⟩
      rw [show (3 - 1) * 3 * (3 + 1) = 2 ^ 3 * 3 by norm_num,
        cardFactors_mul (by norm_num) (by norm_num), cardFactors_apply_prime_pow Nat.prime_two,
        cardFactors_apply_prime Nat.prime_three]
      try norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show (5 - 1) * 5 * (5 + 1) = 2 ^ 3 * 3 * 5 by norm_num,
        cardFactors_mul (by norm_num) (by norm_num), cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three,
        cardFactors_apply_prime (by norm_num)]
      try norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show (7 - 1) * 7 * (7 + 1) = 2 ^ 4 * 3 * 7 by norm_num,
        cardFactors_mul (by norm_num) (by norm_num), cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three,
        cardFactors_apply_prime (by norm_num)]
      try norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show (11 - 1) * 11 * (11 + 1) = 2 ^ 3 * 3 * 5 * 11 by norm_num,
        cardFactors_mul (by norm_num) (by norm_num), cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three,
        cardFactors_apply_prime (by norm_num), cardFactors_apply_prime (by norm_num)]
      try norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show (13 - 1) * 13 * (13 + 1) = 2 ^ 3 * 3 * 7 * 13 by norm_num,
        cardFactors_mul (by norm_num) (by norm_num), cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three,
        cardFactors_apply_prime (by norm_num), cardFactors_apply_prime (by norm_num)]
      try norm_num
  exact ⟨⟨key.1, by omega⟩, by omega⟩

end OMA.A106639Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a106639.main := by
  intro p
  constructor
  · rintro ⟨⟨hp, -⟩, h⟩
    exact OMA.A106639Proof.fwd p hp h
  · exact OMA.A106639Proof.bwd p
