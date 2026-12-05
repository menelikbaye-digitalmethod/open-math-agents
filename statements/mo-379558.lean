import Mathlib

/-!
# Primes pass the Miller-Rabin test

Source: https://mathoverflow.net/questions/379558
Credit: @zarnab222-dev

The source defines P(a) as the set of N such that, writing N = 1 + 2^k r with r odd, either N divides
a^r - 1 or N divides a^(2^m r) + 1 for some m < k, and P(S) as the intersection of P(a) over a in S,
and states: If P is the set of primes, then clearly P is contained in P(S). This states that assertion
for every set S of natural numbers and every prime N not dividing any element of S. The exclusion is
necessary and standard for Miller-Rabin bases: if N divides a then a^r - 1 and a^(2^m r) + 1 are
congruent to -1 and 1 modulo N, so the condition fails (for N > 2), for instance for N in S when S is a
set of primes as the source suggests. Divisibility is taken in the integers, so a^r - 1 is not truncated.
-/

namespace OMA.S_mo_379558

/-- a is a Miller-Rabin witness for N, in the source's sense (N lies in P(a)). -/
def Witness (a N : ℕ) : Prop :=
  ∀ k r : ℕ, N = 1 + 2 ^ k * r → Odd r →
    ((N : ℤ) ∣ (a : ℤ) ^ r - 1 ∨ ∃ m < k, (N : ℤ) ∣ (a : ℤ) ^ (2 ^ m * r) + 1)

/-- N lies in P(S). -/
def InP (S : Set ℕ) (N : ℕ) : Prop := ∀ a ∈ S, Witness a N

theorem main : ∀ (S : Set ℕ) (N : ℕ), N.Prime → (∀ a ∈ S, ¬ N ∣ a) → InP S N := by
  sorry

end OMA.S_mo_379558
