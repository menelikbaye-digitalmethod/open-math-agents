import OMAStatements.S_oeis_a004277

-- Reduction oeis-a004277.R1 of A004277: the prime gaps are exactly 1 and the positive even numbers.
-- Credit: @PieLord757
-- Proved here: every gap is 1 (between 2 and 3) or a positive even number (two odd primes), and
-- the gap 1 occurs. What remains is that every positive even number occurs as a gap between
-- consecutive primes: H1 for gaps up to 100, H2 for gaps above 100.

namespace OMA.R_oeis_a004277_R1

open OMA.S_oeis_a004277

/-- Every positive even number up to 100 is a gap between consecutive primes. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → Even k → k ≤ 100 → ∃ n : ℕ, primeGap n = k

/-- Every even number above 100 is a gap between consecutive primes. -/
def H2 : Prop := ∀ k : ℕ, 100 < k → Even k → ∃ n : ℕ, primeGap n = k

lemma nth_odd (m : ℕ) : Odd (Nat.nth Nat.Prime (m + 1)) := by
  have hp := Nat.prime_nth_prime (m + 1)
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (m + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004277.main := by
  intro h1 h2
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero =>
      left
      show Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
      rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    | succ m =>
      right
      have hlt : Nat.nth Nat.Prime (m + 1) < Nat.nth Nat.Prime (m + 1 + 1) :=
        Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
      refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
      exact Nat.Odd.sub_odd (nth_odd (m + 1)) (nth_odd m)
  · intro hk
    rcases hk with h | ⟨hpos, hev⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨0, ?_⟩
      show Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
      rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    · by_cases hle : k ≤ 100
      · exact h1 k hpos hev hle
      · exact h2 k (by omega) hev

end OMA.R_oeis_a004277_R1
