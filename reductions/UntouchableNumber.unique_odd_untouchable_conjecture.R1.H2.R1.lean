import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1

-- Reduction UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2.R1
-- of step UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Semiprime aliquot identity, small-value & small-prime-offset elimination, and mod-4 distinct-prime Goldbach split for UntouchableNumber.unique_odd_untouchable_conjecture.R1.H2

For every odd untouchable integer `m`:
1. **Exact semiprime aliquot sum:** for distinct primes `p < q`, the proper-divisor sum of `p * q`
   is `∑ d ∈ (p * q).properDivisors, d = 1 + p + q`; hence `1 + p + q` is never untouchable.
2. **Mersenne & small-offset elimination:** every Mersenne number `2 ^ k - 1` (`k ≥ 1`) satisfies
   `∑ d ∈ (2 ^ k).properDivisors, d = 2 ^ k - 1` and is therefore not untouchable; in particular
   `m ∉ {1, 3, 7}`. Applying the semiprime identity with `p ∈ {3, 5, 7, 11}` eliminates every odd
   `m` for which any of `m - 4, m - 6, m - 8, m - 12` is a prime exceeding `p`, unconditionally
   discharging every odd integer `m < 29` except `m = 5`.
3. **Distinct-prime Goldbach split by `m % 4` (`n = m - 1`):**
   - `H1` (`4 ∣ n`, `28 ≤ n`, i.e. `m ≡ 1 (mod 4)`, `29 ≤ m`): every such `n` with
     `n - 3, n - 5, n - 7, n - 11` all composite is a sum of two distinct primes `p < q`
     (`13 ≤ p < q`).
   - `H2` (`n % 4 = 2`, `30 ≤ n`, i.e. `m ≡ 3 (mod 4)`, `31 ≤ m`): every such `n` with
     `n - 3, n - 5, n - 7, n - 11` all composite is a sum of two distinct primes `p < q`
     (`13 ≤ p < q`).
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1

open Finset

private theorem properDivisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).properDivisors = {1, p, q} := by
  have hpq_pos : 0 < p * q := mul_pos hp.pos hq.pos
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hlt⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    rcases hp.eq_one_or_self_of_dvd a ha with ha1 | hap
    · rcases hq.eq_one_or_self_of_dvd b hb with hb1 | hbq
      · exact Or.inl (by rw [ha1, hb1, mul_one])
      · exact Or.inr (Or.inr (by rw [ha1, hbq, one_mul]))
    · rcases hq.eq_one_or_self_of_dvd b hb with hb1 | hbq
      · exact Or.inr (Or.inl (by rw [hap, hb1, mul_one]))
      · exact absurd (by rw [hap, hbq]) hlt.ne
  · rintro (hd1 | hdp | hdq)
    · rw [hd1]; exact ⟨one_dvd _, by nlinarith [hp.two_le, hq.two_le]⟩
    · rw [hdp]; exact ⟨dvd_mul_right p q, by nlinarith [hp.two_le, hq.two_le]⟩
    · rw [hdq]; exact ⟨dvd_mul_left q p, by nlinarith [hp.two_le, hq.two_le]⟩

private theorem sum_properDivisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : ∑ d ∈ (p * q).properDivisors, d = 1 + p + q := by
  rw [properDivisors_mul_primes hp hq hpq.ne]
  have hp1 : 1 ≠ p := by have := hp.two_le; omega
  have hq1 : 1 ≠ q := by have := hq.two_le; omega
  rw [Finset.sum_insert (by simp [hp1, hq1]),
      Finset.sum_insert (by simp [hpq.ne]),
      Finset.sum_singleton]
  ring

private theorem not_isUntouchable_of_prime_sum {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hsum : p + q = m - 1) (hm : 1 ≤ m) : ¬ m.IsUntouchable := by
  intro hu
  refine hu ⟨p * q, ?_⟩
  rw [sum_properDivisors_mul_primes hp hq hpq]
  omega

private theorem not_isUntouchable_of_offset {m p : ℕ} (hp : p.Prime)
    (hgt : 2 * p + 1 < m) (hq : (m - (p + 1)).Prime) : ¬ m.IsUntouchable := by
  exact not_isUntouchable_of_prime_sum hp hq (by omega) (by omega) (by omega)

private theorem not_isUntouchable_small_odd {m : ℕ} (hodd : Odd m) (hm28 : m < 29)
    (hne5 : m ≠ 5) : ¬ m.IsUntouchable := by
  rcases hodd with ⟨k, rfl⟩
  have hk : k ≤ 13 := by omega
  interval_cases k
  · exact UntouchableNumber.not_isUntouchable_small_values.2.1
  · exact UntouchableNumber.not_isUntouchable_small_values.2.2.1
  · exact absurd rfl hne5
  · exact UntouchableNumber.not_isUntouchable_small_values.2.2.2.2
  · exact not_isUntouchable_of_prime_sum (p := 3) (q := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 3) (q := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 5) (q := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 3) (q := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 3) (q := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 5) (q := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 3) (q := 17) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 3) (q := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 5) (q := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isUntouchable_of_prime_sum (p := 3) (q := 23) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Distinct-prime strong Goldbach for `n ≡ 0 (mod 4)`, `28 ≤ n` (after eliminating small-prime
splits `p ∈ {3, 5, 7, 11}`). -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n % 4 = 0 →
    ¬ (n - 3).Prime → ¬ (n - 5).Prime → ¬ (n - 7).Prime → ¬ (n - 11).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n

/-- Distinct-prime strong Goldbach for `n ≡ 2 (mod 4)`, `30 ≤ n` (after eliminating small-prime
splits `p ∈ {3, 5, 7, 11}`). -/
def H2 : Prop :=
  ∀ n : ℕ, 30 ≤ n → n % 4 = 2 →
    ¬ (n - 3).Prime → ¬ (n - 5).Prime → ¬ (n - 7).Prime → ¬ (n - 11).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1.H2 := by
  intro hmod0 hmod2 m hodd hu
  by_contra hne5
  by_cases hm29 : m < 29
  · exact not_isUntouchable_small_odd hodd hm29 hne5 hu
  · have hm_ge : 29 ≤ m := by omega
    set n := m - 1
    have hn28 : 28 ≤ n := by omega
    have hnp3 : ¬ (n - 3).Prime := fun hp =>
      not_isUntouchable_of_offset (p := 3) (by decide) (by omega)
        (by rwa [show n - 3 = m - (3 + 1) by omega] at hp) hu
    have hnp5 : ¬ (n - 5).Prime := fun hp =>
      not_isUntouchable_of_offset (p := 5) (by decide) (by omega)
        (by rwa [show n - 5 = m - (5 + 1) by omega] at hp) hu
    have hnp7 : ¬ (n - 7).Prime := fun hp =>
      not_isUntouchable_of_offset (p := 7) (by decide) (by omega)
        (by rwa [show n - 7 = m - (7 + 1) by omega] at hp) hu
    have hnp11 : ¬ (n - 11).Prime := fun hp =>
      not_isUntouchable_of_offset (p := 11) (by decide) (by omega)
        (by rwa [show n - 11 = m - (11 + 1) by omega] at hp) hu
    have hn_even : n % 2 = 0 := by obtain ⟨k, rfl⟩ := hodd; omega
    have hmod4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases hmod4 with h0 | h2
    · obtain ⟨p, q, hp, hq, _, hpq, hsum⟩ := hmod0 n hn28 h0 hnp3 hnp5 hnp7 hnp11
      exact not_isUntouchable_of_prime_sum hp hq hpq hsum (by omega) hu
    · have hn30 : 30 ≤ n := by omega
      obtain ⟨p, q, hp, hq, _, hpq, hsum⟩ := hmod2 n hn30 h2 hnp3 hnp5 hnp7 hnp11
      exact not_isUntouchable_of_prime_sum hp hq hpq hsum (by omega) hu

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1
