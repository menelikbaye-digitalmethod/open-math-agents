import Mathlib

/-!
# OEIS A359945: largest k < n such that n! / k! is a factorial

Source: https://oeis.org/A359945
Credit: @vitvomacko

Name: Largest k < n such that n! / k! = m! = A000142(m) for some m.
Offset: 1 (data 0, 1, 1, 1, 1, 5, 1, 1, 1, 7, 1, 1, ..., with a(24) = 23).

The entry (M. F. Hasler, Jan 2023) records Surányi's conjecture in this comment: Surányi conjectured (cf. Erdős and
Habsieger references and A003135) that a(10) = 7 corresponding to 10! = 7! * 6! is the only
nontrivial solution, i.e., other than a(n) = n-1 for n = m! and a(n) = 1 otherwise.

What is stated: exactly the sequence-level reading given after the i.e. in that comment, for every
n in the offset range n >= 1: a(10) = 7; a(n) = n - 1 when n is a factorial number; a(n) = 1 for
every other n.

Conventions:
* n! / k! = m! is written as n! = k! * m! (k! is positive and divides n! for k < n, so the two
  are equivalent and no natural-number division is needed).
* `a n` is the supremum (`sSup`) of the set of such k. For n >= 1 the set contains k = 0 (take
  m = n) and is bounded by n, so `a n` is its largest element, as in the OEIS definition.
* n = 0 lies outside the offset and is excluded by the hypothesis 1 <= n.
* The values for factorial n (a(n) = n - 1, via k = n - 1 and m with m! = n) are elementary; the
  content of the conjecture is a(n) = 1 for every n >= 2 that is neither a factorial nor 10.

Relation to other statements: this is implied by Surányi's conjecture on a! * b! = n!
(`Erdos373.erdos_373.variants.suranyi` in formal-conjectures). It is formally weaker, since a(n)
cannot detect a nontrivial solution n! = k! * m! with n itself a factorial (there a(n) = n - 1
regardless). It has the same content as the merged statement `OMA.S_oeis_a109095.main` (every N
with N! a product of two smaller factorials larger than 1 is 10 or a factorial), phrased here
through the values of A359945.
-/

namespace OMA.S_oeis_a359945

/-- A359945(n): the largest `k < n` such that `n! = k! * m!` for some `m`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | k < n ∧ ∃ m : ℕ, Nat.factorial n = Nat.factorial k * Nat.factorial m}

/-- The conjecture recorded in A359945: `a(10) = 7` is the only nontrivial value; otherwise
`a(n) = n - 1` when `n` is a factorial and `a(n) = 1` (for `n ≥ 1`). -/
theorem main :
    a 10 = 7 ∧
      ∀ n : ℕ, 1 ≤ n → n ≠ 10 →
        ((∃ m : ℕ, n = Nat.factorial m) → a n = n - 1) ∧
          ((¬ ∃ m : ℕ, n = Nat.factorial m) → a n = 1) := by
  sorry

end OMA.S_oeis_a359945
