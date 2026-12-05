import OMAStatements.S_oeis_a263429

-- Reduction oeis-a263429.R1 of A263429: McIntosh's conjecture on binomial(2p-1, p-1) modulo powers of p.
-- Credit: @PieLord757
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A congruence modulo p^n with n > 4 implies the same congruence modulo p^5, so it suffices to rule out
-- binomial(2p-1, p-1) ≡ 1 (mod p^5). For p = 2 and p = 3 this is a direct check (3 mod 32 and 10 mod 243).
-- The remaining primes p ≥ 5 are split by p mod 4 into the two steps below.

namespace OMA.R_oeis_a263429_R1

/-- No prime `p ≥ 5` with `p ≡ 1 (mod 4)` has `binomial(2p-1, p-1) ≡ 1 (mod p^5)`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 →
  ¬ Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 5]

/-- No prime `p ≥ 5` with `p ≡ 3 (mod 4)` has `binomial(2p-1, p-1) ≡ 1 (mod p^5)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 4 = 3 →
  ¬ Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 5]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263429.main := by
  intro h1 h2 n hn p hp h
  have h5 : Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 5] :=
    Nat.ModEq.of_dvd (pow_dvd_pow p (by omega)) h
  by_cases hp2 : p = 2
  · subst hp2
    revert h5
    decide
  by_cases hp3 : p = 3
  · subst hp3
    revert h5
    decide
  have hge : 5 ≤ p := by
    have := hp.two_le
    by_contra hlt
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hp (by decide)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hm | hm
  · exact h1 p hp hge hm h5
  · exact h2 p hp hge hm h5

end OMA.R_oeis_a263429_R1
