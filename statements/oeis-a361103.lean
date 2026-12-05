import Mathlib

/-!
# A361103: a(n) = k such that A360519(k) = A361102(n), or -1 if A361102(n) never appears in
A360519

Source: https://oeis.org/A361103
Credit: @trnorga

`A361102` is `1 together with numbers having at least two distinct prime factors`: the numbers in
the OEIS series `A360519` are required to lie in this set.

`A360519` is the lexicographically earliest infinite sequence of distinct elements of `A361102`
such that, for `n > 2`, `a(n)` has a common factor with `a(n-1)` but not with `a(n-2)`.  The OEIS
entry of `A360519` proves the following characterization: `a(1) = 1`, `a(2) = 6`, and thereafter
`a(n)` is the smallest number `m` not yet in the sequence such that, with `Ker(m)` the set of
primes dividing `m`,

(i) `Ker(m)` meets `Ker(a(n-1))`,
(ii) `Ker(m)` misses `Ker(a(n-2))`, and
(iii) `Ker(m)` is not contained in `Ker(a(n-1))`.

Condition (iii) together with (i) already forces `m` to have at least two distinct prime factors,
so no separate membership clause in `A361102` is needed, in agreement with the OEIS entry.  The
characterization therefore determines `A360519` uniquely, which is how `IsA360519` pins it down.

The conjecture labelled in `A361103` is that this sequence of indices is `a permutation of the
natural numbers (and if so, -1 will never appear)`, equivalently (OEIS comment on `A360519`) that
`A360519` is a permutation of `A361102`.  The single claim below is the open content: no element
of `A361102` is missed.  Injectivity is forced by the clause `not yet in the sequence`, and since
`A361102` is strictly increasing, surjectivity onto it is exactly the statement that the map
`n ↦ k` with `A360519(k) = A361102(n)` is a bijection of `ℕ \ {0}` with itself, i.e. that `-1`
never appears.

Terms checked against the OEIS b-files: the recurrence above reproduces the first 400 terms of
`b360519.txt` (offset 1) exactly, and the induced index sequence starts
`1, 2, 3, 6, 11, 14, 10, 7, 5, 16, 19, 28, 20, 23, 9, 24, 4, 27, 32, 18, 15, 31, 36, 34`,
matching the displayed terms of `A361103`.
-/

namespace OMA.S_oeis_a361103

/-- The members of `A361102`: `1` together with the numbers having at least two distinct prime
factors. -/
def IsA361102 (m : ℕ) : Prop :=
  m = 1 ∨ 2 ≤ m.primeFactors.card

/-- The kernel `Ker(m)` of `m`: the finite set of primes dividing `m`. -/
def Ker (m : ℕ) : Finset ℕ :=
  m.primeFactors

/-- The admissibility conditions (i)--(iii) of the OEIS characterization of `A360519` for a
candidate `m`, given the two previous terms `prev2 = a(n-2)`, `prev1 = a(n-1)` and the finite
set `used` of terms that already occur. -/
def Admissible (prev2 prev1 : ℕ) (used : Finset ℕ) (m : ℕ) : Prop :=
  (Ker m ∩ Ker prev1).Nonempty ∧ Ker m ∩ Ker prev2 = ∅ ∧
    (∃ p ∈ Ker m, p ∉ Ker prev1) ∧ m ∉ used

/-- `r` is the sequence `A360519`, in the form of the characterization proved in its OEIS entry:
`r 0 = 1`, `r 1 = 6`, and for `n ≥ 2` the term `r n` is the smallest admissible number that has
not occurred among `r 0, ..., r (n-1)`. -/
def IsA360519 (r : ℕ → ℕ) : Prop :=
  r 0 = 1 ∧ r 1 = 6 ∧
    ∀ n, 2 ≤ n →
      Admissible (r (n - 2)) (r (n - 1)) ((Finset.range n).image r) (r n) ∧
        ∀ m, m < r n → ¬ Admissible (r (n - 2)) (r (n - 1)) ((Finset.range n).image r) m

/-- Conjecture of `A361103` and of `A360519`: every number with at least two distinct prime
factors occurs in `A360519`, so `A361103` is a permutation of the natural numbers and `-1` never
appears. -/
theorem main : ∀ r : ℕ → ℕ, IsA360519 r → ∀ m : ℕ, IsA361102 m → ∃ n : ℕ, r n = m := by
  sorry

end OMA.S_oeis_a361103
