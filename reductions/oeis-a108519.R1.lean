import OMAStatements.S_oeis_a108519

-- Reduction oeis-a108519.R1 of A108519: smallest m such that (10^n)! - m is prime.
-- Credit: @PieLord757
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write N = 10^n. If some m ≤ N^2 makes N! - m prime, then the least such m is at most N^2. Were it
-- composite, its least prime factor d would satisfy d^2 ≤ m ≤ N^2, so d ≤ N and d divides N!, hence
-- d divides the prime N! - m, forcing N! - m = d ≤ N, which is impossible since N! - N^2 > N. And m = 0
-- is impossible as N! is not prime. So the conjecture follows from the existence of a prime in
-- [N! - N^2, N!]; the two steps below state that existence for odd and for even n.

namespace OMA.R_oeis_a108519_R1

open OMA.S_oeis_a108519 Nat

/-- For odd `n`, some `m ≤ (10^n)^2` makes `(10^n)! - m` prime. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 1 → ∃ m : ℕ, m ≤ (10 ^ n) ^ 2 ∧ ((10 ^ n)! - m).Prime

/-- For even `n ≥ 2`, some `m ≤ (10^n)^2` makes `(10^n)! - m` prime. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 2 = 0 → ∃ m : ℕ, m ≤ (10 ^ n) ^ 2 ∧ ((10 ^ n)! - m).Prime

lemma sq_add_lt_factorial : ∀ k : ℕ, 5 ≤ k → k ^ 2 + k < k ! := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108519.main := by
  intro h1 h2 n hn
  set N := 10 ^ n with hN
  have hN10 : 10 ≤ N := by
    rw [hN]
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨m0, hm0, hp0⟩ : ∃ m : ℕ, m ≤ N ^ 2 ∧ (N.factorial - m).Prime := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h2 n hn h
    · exact h1 n h
  have hne : {m : ℕ | (N.factorial - m).Prime}.Nonempty := ⟨m0, hp0⟩
  have hmem : (N.factorial - a n).Prime := by
    have := Nat.sInf_mem hne
    exact this
  have hle : a n ≤ N ^ 2 := le_trans (Nat.sInf_le hp0) hm0
  have hbig := sq_add_lt_factorial N (by omega)
  by_cases h0 : a n = 0
  · exfalso
    rw [h0, Nat.sub_zero] at hmem
    have h2d : 2 ∣ N.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    rcases hmem.eq_one_or_self_of_dvd 2 h2d with h | h
    · omega
    · omega
  by_cases h1' : a n = 1
  · left; exact h1'
  right
  by_contra hnp
  have hpos : 0 < a n := Nat.pos_of_ne_zero h0
  have hd := Nat.minFac_sq_le_self hpos hnp
  have hdp : (a n).minFac.Prime := Nat.minFac_prime h1'
  have hdN : (a n).minFac ≤ N := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hdfact : (a n).minFac ∣ N.factorial := Nat.dvd_factorial hdp.pos hdN
  have hdsub : (a n).minFac ∣ N.factorial - a n := Nat.dvd_sub hdfact (Nat.minFac_dvd _)
  rcases hmem.eq_one_or_self_of_dvd _ hdsub with h | h
  · exact hdp.one_lt.ne' h
  · omega

end OMA.R_oeis_a108519_R1
