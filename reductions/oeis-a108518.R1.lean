import OMAStatements.S_oeis_a108518

-- Reduction oeis-a108518.R1 of A108518: a(n) is the smallest natural number m such that (10^n)! + m is prime.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a108518_R1

open Nat

/-- The case `n = 2`: some `m < 101 ^ 2` makes `100! + m` prime. -/
def H1 : Prop := ∃ m : ℕ, m < (10 ^ 2 + 1) ^ 2 ∧ ((10 ^ 2)! + m).Prime

/-- The cases `n ≥ 3`: with `N = 10 ^ n`, some `m < (N + 1) ^ 2` makes `N! + m` prime
(a prime gap bound after `N!`, far weaker than the heuristic gap of size about `N log N`). -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ m : ℕ, m < (10 ^ n + 1) ^ 2 ∧ ((10 ^ n)! + m).Prime

/-- `N!` is not prime once `N ≥ 3`, since both `2` and `3` divide it. -/
theorem factorial_not_prime (N : ℕ) (hN : 3 ≤ N) : ¬ (N !).Prime := by
  intro hp
  have h2 : 2 ∣ N ! := Nat.dvd_factorial (by norm_num) (by omega)
  have h3 : 3 ∣ N ! := Nat.dvd_factorial (by norm_num) hN
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
  · omega
  rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h'
  · omega
  omega

/-- The general argument: if `N!` is not prime and some `N! + m₀` with `m₀ < (N + 1) ^ 2` is prime,
then the least `m` with `N! + m` prime is `1` or a prime. A composite least `m` would have its least
prime factor `p` either `≤ N` (then `p` divides `N! + m`, which is prime and larger than `p`) or
`> N` (then `m ≥ p ^ 2 ≥ (N + 1) ^ 2 > m₀ ≥ m`). -/
theorem least_noncomposite (N : ℕ) (hN : ¬ (N !).Prime) (m₀ : ℕ) (hm₀ : m₀ < (N + 1) ^ 2)
    (hp : (N ! + m₀).Prime) :
    sInf {m : ℕ | (N ! + m).Prime} = 1 ∨ (sInf {m : ℕ | (N ! + m).Prime}).Prime := by
  have hne : ({m : ℕ | (N ! + m).Prime} : Set ℕ).Nonempty := ⟨m₀, hp⟩
  have hmem : sInf {m : ℕ | (N ! + m).Prime} ∈ {m : ℕ | (N ! + m).Prime} := Nat.sInf_mem hne
  have hle : sInf {m : ℕ | (N ! + m).Prime} ≤ m₀ := Nat.sInf_le hp
  generalize sInf {m : ℕ | (N ! + m).Prime} = a at hmem hle ⊢
  have hpa : (N ! + a).Prime := hmem
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.mp hcon
  have ha0 : a ≠ 0 := by
    rintro h0
    rw [h0, Nat.add_zero] at hpa
    exact hN hpa
  have hpos : 0 < a := Nat.pos_of_ne_zero ha0
  have hsq : a.minFac ^ 2 ≤ a := Nat.minFac_sq_le_self hpos h2
  have hmp : a.minFac.Prime := Nat.minFac_prime h1
  have hdvd : a.minFac ∣ a := Nat.minFac_dvd a
  rcases le_or_gt a.minFac N with hle' | hlt
  · have hd1 : a.minFac ∣ N ! := Nat.dvd_factorial hmp.pos hle'
    have hd : a.minFac ∣ N ! + a := dvd_add hd1 hdvd
    rcases hpa.eq_one_or_self_of_dvd _ hd with h | h
    · exact hmp.one_lt.ne' h
    · have h3 : a.minFac ≤ a := Nat.minFac_le hpos
      have h4 : 0 < N ! := Nat.factorial_pos N
      omega
  · have h5 : (N + 1) ^ 2 ≤ a.minFac ^ 2 := Nat.pow_le_pow_left hlt 2
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108518.main := by
  intro h1 h2 n
  show sInf {m : ℕ | ((10 ^ n)! + m).Prime} = 1 ∨ (sInf {m : ℕ | ((10 ^ n)! + m).Prime}).Prime
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · exact least_noncomposite (10 ^ 0) (by norm_num [Nat.factorial]) 1 (by norm_num)
        (by norm_num [Nat.factorial])
    · exact least_noncomposite (10 ^ 1) (factorial_not_prime _ (by norm_num)) 11 (by norm_num)
        (by norm_num [Nat.factorial])
    · obtain ⟨m, hm, hp⟩ := h1
      exact least_noncomposite (10 ^ 2) (factorial_not_prime _ (by norm_num)) m hm hp
  · obtain ⟨m, hm, hp⟩ := h2 n hn
    have h10 : 3 ≤ 10 ^ n :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ n))
    exact least_noncomposite (10 ^ n) (factorial_not_prime _ h10) m hm hp

end OMA.R_oeis_a108518_R1
