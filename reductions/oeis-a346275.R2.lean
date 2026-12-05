import OMAStatements.S_oeis_a346275

-- Reduction oeis-a346275.R2 of A346275: Number of n-digit primes with digital product = 3.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Covering part proved here: n = 4, 5, 6, 12 by explicit factors (3, 7, 23, 461); 6 not dividing n by the
-- prime 7, 16 not dividing n by 17, 18 not dividing n by 19 (10 is a primitive root mod 7, 17, 19).
-- H1 is the remaining Artin-type core (144 | n): a full-reptend prime p <= n+1 with p-1 not dividing n.
-- H2 is the elementary lemma: such a prime divides one of the n numbers.

namespace OMA.R_oeis_a346275_R2

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → 144 ∣ n →
    ∃ p : ℕ, p.Prime ∧ orderOf (10 : ZMod p) = p - 1 ∧ p ≤ n + 1 ∧ ¬ (p - 1) ∣ n

def H2 : Prop := ∀ p n : ℕ, p.Prime → orderOf (10 : ZMod p) = p - 1 → p ≤ n + 1 →
    ¬ (p - 1) ∣ n → ∃ i : ℕ, i < n ∧ p ∣ (10 ^ n - 1) / 9 + 2 * 10 ^ i

theorem pow_ten_ge (n : ℕ) (hn : 4 ≤ n) : 9 * (n + 2) + 1 ≤ 10 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem big (n i : ℕ) (hn : 4 ≤ n) : n + 1 < (10 ^ n - 1) / 9 + 2 * 10 ^ i := by
  have h1 := pow_ten_ge n hn
  have h2 : n + 2 ≤ (10 ^ n - 1) / 9 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have h3 : 0 < 10 ^ i := by positivity
  omega

theorem not_prime_of_dvd (p n i : ℕ) (hp : p.Prime) (hpn : p ≤ n + 1) (hn : 4 ≤ n)
    (hd : p ∣ (10 ^ n - 1) / 9 + 2 * 10 ^ i) :
    ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime := by
  intro hN
  have hb := big n i hn
  rcases (Nat.Prime.eq_one_or_self_of_dvd hN p hd) with h | h
  · exact hp.one_lt.ne' h
  · omega

theorem ord7 : orderOf (10 : ZMod 7) = 7 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ord17 : orderOf (10 : ZMod 17) = 17 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem ord19 : orderOf (10 : ZMod 19) = 19 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346275.main := by
  intro h1 h2 n hn
  have use : ∀ p : ℕ, p.Prime → orderOf (10 : ZMod p) = p - 1 → p ≤ n + 1 → ¬ (p - 1) ∣ n →
      ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime := by
    intro p hp ho hpn hd
    obtain ⟨i, hi, hdi⟩ := h2 p n hp ho hpn hd
    exact ⟨i, hi, not_prime_of_dvd p n i hp hpn hn hdi⟩
  by_cases h4 : n = 4
  · subst h4; exact ⟨0, by norm_num, by norm_num⟩
  by_cases h5 : n = 5
  · subst h5; exact ⟨3, by norm_num, by norm_num⟩
  by_cases h6 : n = 6
  · subst h6; exact ⟨0, by norm_num, by norm_num⟩
  by_cases h12 : n = 12
  · subst h12; exact ⟨0, by norm_num, by norm_num⟩
  by_cases d6 : 6 ∣ n
  · by_cases d16 : 16 ∣ n
    · by_cases d18 : 18 ∣ n
      · have d144 : 144 ∣ n := by omega
        obtain ⟨p, hp, ho, hpn, hd⟩ := h1 n hn d144
        exact use p hp ho hpn hd
      · have : 48 ≤ n := by omega
        exact use 19 (by norm_num) ord19 (by omega) (by simpa using d18)
    · have : 18 ≤ n := by omega
      exact use 17 (by norm_num) ord17 (by omega) (by simpa using d16)
  · exact use 7 (by norm_num) ord7 (by omega) (by simpa using d6)

end OMA.R_oeis_a346275_R2
