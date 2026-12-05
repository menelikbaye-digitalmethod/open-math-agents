import Mathlib

/-!
# OEIS A338929: least prime p > A072668(n) with p ≡ 1 (mod A072668(n))

Source: https://oeis.org/A338929
Credit: Sudharsan Rajendiran

A338929(n) is the smallest prime `p` larger than `A072668(n)` such that `p ≡ 1 (mod A072668(n))`,
where A072668 lists the numbers one less than composite numbers (3, 5, 7, 8, 9, 11, ...). The entry
conjectures:

1. As `n` approaches infinity, the probability that a prime number is a term in this sequence
   approaches 1.
2. There are infinitely many primes that are not terms in this sequence.

Conventions: the set of terms is described directly as the set of least primes `p > m` with
`p ≡ 1 [MOD m]`, over all `m` with `m + 1` composite (`4 ≤ m + 1` and `m + 1` not prime). The
probability in part 1 is read as the relative density among the primes: the proportion of primes
`p ≤ N` that are terms tends to 1 as `N → ∞`. Part 2 is `Set.Infinite`.
-/

namespace OMA.S_oeis_a338929

/-- `m` is a term of A072668: `m + 1` is composite. -/
def IsA072668 (m : ℕ) : Prop := 4 ≤ m + 1 ∧ ¬ (m + 1).Prime

/-- `p` is a term of A338929: for some `m` in A072668, `p` is the least prime `> m` that is
`≡ 1 (mod m)`. -/
def IsTerm (p : ℕ) : Prop :=
  ∃ m : ℕ, IsA072668 m ∧ IsLeast {q : ℕ | q.Prime ∧ m < q ∧ q ≡ 1 [MOD m]} p

open Classical in
theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ IsTerm p)).card : ℝ) /
        (((Finset.range (N + 1)).filter (fun p => p.Prime)).card : ℝ))
      Filter.atTop (nhds 1) ∧
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ IsTerm p} := by
  sorry

end OMA.S_oeis_a338929
