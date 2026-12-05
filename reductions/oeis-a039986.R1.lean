import OMAStatements.S_oeis_a039986

-- Reduction oeis-a039986.R1 of A039986: Primes such that every distinct permutation of digits is composite (including permutations with leading zeros).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a039986: up to six digits, seven or eight digits, and the open rest

The target says every term of A039986 with at least four distinct digits is one of the `19` listed numbers. Whether
`p` is a term depends only on the multiset of its digits, and a multiset with two prime permutations has no term.
This splits the target by the number of digits.

* `H1` (finite, provable): at most six digits. A kernel check over all digit multisets of length `4` to `6` either
  excludes the multiset (fewer than four distinct digits, digit sum divisible by `3`, or no digit in `{1, 3, 7, 9}`,
  so every permutation is divisible by `3`, `2` or `5`) or exhibits two prime permutations, or one prime permutation
  that is a listed term or starts with a zero (`0257`, `0487`, `05657`). Two multisets (`0469`, `22478`) have no prime
  permutation at all. This leaves the `18` listed terms below `10 ^ 6`.
* `H2` (finite): seven or eight digits, where the only term is `55555429`. Own computation: of the `19815` multisets
  of length `7` or `8` that pass the filters, only `{2, 4, 5, 5, 5, 5, 5, 9}` has fewer than two prime permutations.
  The same kernel check would need trial division up to `10 ^ 4` for all of them.
* `H3` (open): no term with nine or more digits has four distinct digits. Each long multiset needs a second prime
  permutation, which is a prime in a sparse non-interval set (near-repdigits `d ^ (L - 3) b c e` are the hard case).

`main` combines them.
-/

namespace OMA.R_oeis_a039986_R1

open OMA.S_oeis_a039986

/-- At most six digits. -/
def H1 : Prop :=
  ∀ p : ℕ, p < 10 ^ 6 → InA039986 p → 4 ≤ (Nat.digits 10 p).toFinset.card → p ∈ knownFourDistinct

/-- Seven or eight digits: only `55555429`. -/
def H2 : Prop :=
  ∀ p : ℕ, 10 ^ 6 ≤ p → p < 10 ^ 8 → InA039986 p → 4 ≤ (Nat.digits 10 p).toFinset.card →
    p = 55555429

/-- Nine or more digits: at most three distinct digits. -/
def H3 : Prop :=
  ∀ p : ℕ, 10 ^ 8 ≤ p → InA039986 p → (Nat.digits 10 p).toFinset.card < 4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a039986.main := by
  intro h1 h2 h3 p hp hc
  by_cases h6 : p < 10 ^ 6
  · exact h1 p h6 hp hc
  · by_cases h8 : p < 10 ^ 8
    · rw [h2 p (by omega) h8 hp hc]
      decide
    · exact absurd hc (not_le.2 (h3 p (by omega) hp))

end OMA.R_oeis_a039986_R1
