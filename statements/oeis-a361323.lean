import Mathlib

/-!
# A361323: a(n) = k such that A000469(k) = A361321(n)

Source: https://oeis.org/A361323
Credit: @trnorga

`A000469` is the sequence of nonprime squarefree numbers, that is `1` together with the
products of two or more distinct primes.

`A361321` is the lexicographically earliest infinite sequence of distinct elements of `A000469`
such that, for `n > 2`, `a(n)` has a common factor with `a(n-1)` but not with `a(n-2)`.
The OEIS entry of `A361321` records the following characterization as a Theorem: `a(1) = 1`,
`a(2) = 6`, and thereafter `a(n)` is the smallest nonprime squarefree number `m` not yet in the
sequence such that

(i) `gcd(m, a(n-1)) > 1`,
(ii) `gcd(m, a(n-2)) = 1`, and
(iii) `m` does not divide `a(n-1)`.

That characterization determines `A361321` uniquely, which is how `IsA361321` below pins it down.

The conjecture stated here is the one labelled in both entries: `A361323` is
`conjectured to be a permutation of the natural numbers`, equivalently `A361321` is
`a permutation of A000469` (OEIS comment on `A361321`).  The parenthetical remark in the entry,
that failure would mean some `k` with `A000469(k)` not appearing in `A361321`, identifies the
open content as surjectivity: no nonprime squarefree number is missed.  Injectivity is already
forced by the clause `m not yet in the sequence`, so surjectivity alone is the whole gap; it is
stated as the single claim below.  Since `A000469` is strictly increasing, surjectivity of
`A361321` onto `A000469` is exactly the statement that the sequence of indices
`n ↦ k` with `A000469(k) = A361321(n)` is a bijection of `ℕ \ {0}` with itself.

Terms checked against the OEIS b-files: the recurrence above reproduces the first 300 terms of
`b361321.txt` (offset 1) exactly, and the induced index sequence starts
`1, 2, 3, 12, 6, 10, 7, 4, 33, 14, 5, 18, 27, 15, 8, 22, 30, 11, 13, 19, 17, 45, 25, 9, 24`,
matching the displayed terms of `A361323`.
-/

namespace OMA.S_oeis_a361323

/-- The members of `A000469`: the nonprime squarefree numbers, i.e. `1` together with the
products of two or more distinct primes. -/
def IsA000469 (m : ℕ) : Prop :=
  Squarefree m ∧ ¬ m.Prime

/-- The admissibility conditions (i)--(iii) of the OEIS characterization of `A361321` for a
candidate `m`, given the two previous terms `prev2 = a(n-2)`, `prev1 = a(n-1)` and the finite
set `used` of terms that already occur. -/
def Admissible (prev2 prev1 : ℕ) (used : Finset ℕ) (m : ℕ) : Prop :=
  IsA000469 m ∧ m ∉ used ∧ 1 < Nat.gcd m prev1 ∧ Nat.gcd m prev2 = 1 ∧ ¬ m ∣ prev1

/-- `r` is the sequence `A361321`, in the form of the characterization proved in its OEIS
entry: `r 0 = 1`, `r 1 = 6`, and for `n ≥ 2` the term `r n` is the smallest admissible number
that has not occurred among `r 0, ..., r (n-1)`. -/
def IsA361321 (r : ℕ → ℕ) : Prop :=
  r 0 = 1 ∧ r 1 = 6 ∧
    ∀ n, 2 ≤ n →
      Admissible (r (n - 2)) (r (n - 1)) ((Finset.range n).image r) (r n) ∧
        ∀ m, m < r n → ¬ Admissible (r (n - 2)) (r (n - 1)) ((Finset.range n).image r) m

/-- Conjecture of `A361323` and of `A361321`: every nonprime squarefree number occurs in
`A361321`, so `A361323` is a permutation of the natural numbers. -/
theorem main : ∀ r : ℕ → ℕ, IsA361321 r → ∀ m : ℕ, IsA000469 m → ∃ n : ℕ, r n = m := by
  sorry

end OMA.S_oeis_a361323
