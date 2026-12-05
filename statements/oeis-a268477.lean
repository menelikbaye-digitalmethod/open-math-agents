import Mathlib

/-!
# A268477: Balanced odious primes.

Source: https://oeis.org/A268477
Credit: @Mingjaam

If pi_1(m) is the number of evil primes (A027699) not exceeding m and pi_2(m) is
the number of odious primes (A027697) not exceeding m, then the source conjectures
(2007-conjecture): pi_1(m) <= pi_2(m) for all natural m except m = 5 and m = 6.

Reading used here: a number is evil if it has an even number of 1's in its binary
expansion (A001969) and odious if it has an odd number of 1's (A001970); "evil
primes" and "odious primes" are the primes that are evil and odious respectively
(A027699, A027697). The two exceptions are real: at m = 5 and m = 6 the evil primes
not exceeding m are 3 and 5 while the only odious prime not exceeding m is 2.
-/

namespace OMA.S_oeis_a268477

/-- The number of 1's in the binary expansion of n. -/
noncomputable def popcount (n : ℕ) : ℕ := Nat.card {i : ℕ | i ≤ n ∧ (n / 2 ^ i) % 2 = 1}

/-- Evil: even number of 1's in the binary expansion (A001969). -/
def evil (n : ℕ) : Prop := popcount n % 2 = 0

/-- Odious: odd number of 1's in the binary expansion (A001970). -/
def odious (n : ℕ) : Prop := popcount n % 2 = 1

/-- pi_1(m): the number of evil primes not exceeding m. -/
noncomputable def pi_1 (m : ℕ) : ℕ := Nat.card {p : ℕ | Nat.Prime p ∧ p ≤ m ∧ evil p}

/-- pi_2(m): the number of odious primes not exceeding m. -/
noncomputable def pi_2 (m : ℕ) : ℕ := Nat.card {p : ℕ | Nat.Prime p ∧ p ≤ m ∧ odious p}

theorem main : ∀ m : ℕ, m ≠ 5 ∧ m ≠ 6 → pi_1 m ≤ pi_2 m := by
  sorry

end OMA.S_oeis_a268477
