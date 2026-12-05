import OMAStatements.S_oeis_a047949

-- Reduction oeis-a047949.R2 of A047949: a(n) is the largest m such that n-m and n+m are both primes, or -1 if no such m exists.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is Goldbach's conjecture: for n >= 2, `n - m` and `n + m` are primes exactly when
-- `2 * n` is a sum of two primes p <= n <= q, via p = n - m, q = n + m, m = q - n.  This reduction
-- splits it into a checked finite range and the two residue classes of `n` modulo 2 (that is,
-- `2 * n` modulo 4): the `Even n` class is the one where a partition may use the prime 2, the `Odd n`
-- class is the one where 2 * n = 2 (mod 4) and, for n > 2, both primes are odd.  H1 is proved in
-- oeis-a047949.R2.H1 (a checked witness table for 2 <= n <= 20000, twice the OEIS b-file range).

namespace OMA.R_oeis_a047949_R2

/-- The target up to `20000`, checked by a kernel-verified witness table in step `H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 20000 →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- The even part of the open tail: `2 * n` is a sum of two primes and one of them may be 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 20000 < n → Even n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- The odd part of the open tail: `2 * n ≡ 2 (mod 4)`, so both primes of the partition are odd. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → 20000 < n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a047949.main := by
  intro h1 h2 h3 n hn
  by_cases hN : n ≤ 20000
  · exact h1 n hn hN
  · rcases Nat.even_or_odd n with he | ho
    · exact h2 n hn (by omega) he
    · exact h3 n hn (by omega) ho

end OMA.R_oeis_a047949_R2
