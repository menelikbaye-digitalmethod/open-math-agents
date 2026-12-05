import Mathlib

/-!
# A072753 and Goldbach representations

Source: https://oeis.org/A072753
Credit: @mdunn416

The sieve uses Giovanni Resta's residue-class description and the one-based
prime indexing in the OEIS formula. The conditional is John F. Morack's
December 2012 comment. Its bound and conclusion use the same cutoff.
-/

namespace OMA.S_oeis_a072753

/-- The OEIS convention numbers 2 as the first prime. Only positive indices are used. -/
noncomputable def primeAt (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- Cover the integers from 1 through L by choosing two residue classes
for each of the third through the m-th primes. The classes may coincide. -/
def Coverable (m L : ℕ) : Prop :=
  ∃ c d : ℕ → ℕ, ∀ i ∈ Set.Icc 1 L, ∃ j ∈ Set.Icc 3 m,
    i ≡ c j [MOD primeAt j] ∨ i ≡ d j [MOD primeAt j]

/-- Maximum coverable length. The empty interval is coverable. Each prime
in the sieve is at least 5, so the Chinese remainder theorem gives a missed
residue in every period, bounding all lengths by the product of the primes. -/
noncomputable def sieveGap (m : ℕ) : ℕ := sSup {L : ℕ | Coverable m L}

/-- The m-th prime is the largest prime strictly below the square root of 2N,
and m lies in the domain of the OEIS sequence. -/
def SieveIndex (N m : ℕ) : Prop :=
  3 ≤ m ∧ primeAt m ^ 2 < 2 * N ∧ 2 * N ≤ primeAt (m + 1) ^ 2

theorem main :
    ∀ K : ℕ,
      (∀ N m : ℕ, K < N → SieveIndex N m → 3 * sieveGap m < N - 2) →
      ∀ N m : ℕ, K < N → SieveIndex N m →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * N := by
  sorry

end OMA.S_oeis_a072753
