import Mathlib

/-!
# A305579: Consecutive even rows of a greedy array

Source: https://oeis.org/A305579
Sequence authors: Randy L. Ekl and Robert G. Wilson v.
Credit: @MattGaiser

The conjecture concerns the indices k of rows which consist of consecutive even
numbers, and says that these indices form a proper subset of the nonnegative
even integers A005843. Rows start at k >= 1. We index the terms within a row
from zero, so the consecutive-even condition is row k j = k + 2*j together
with evenness.

A candidate is greater than the last term and cannot make a prime by being
added to the sum of any nonempty subset of earlier terms. This is exactly the
rule that no sum of two or more distinct row terms is prime. The stated
algorithm and the displayed example for row 4 allow a prime candidate: the
sample code also tests primality of the candidate, but this conflicts with
the example 4,5, so the prose and example determine the convention here.

An admissible candidate exists at every stage for positive starting values:
for the finitely many nonempty subset sums choose distinct primes, then use
the Chinese remainder theorem to make m plus each sum divisible by its
assigned prime; add a multiple of their product until all those sums exceed
their prime divisors and m exceeds the last term. Thus every step has a least
admissible positive value.
-/

namespace OMA.S_oeis_a305579

noncomputable def allowed (xs : List ℕ) (m : ℕ) : Prop :=
  xs.getLast! < m ∧ ∀ s : Finset ℕ, s ⊆ Finset.range xs.length → s.Nonempty →
    ¬ Nat.Prime (m + ∑ i ∈ s, xs[i]!)

noncomputable def rows (k : ℕ) : ℕ → List ℕ
  | 0 => [k]
  | n + 1 => let xs := rows k n; xs ++ [sInf {m : ℕ | allowed xs m}]

noncomputable def row (k j : ℕ) : ℕ := (rows k j).getLast!

def good (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j : ℕ, Even (row k j) ∧ row k j = k + 2 * j

theorem main : {k : ℕ | good k} ⊂ {k : ℕ | Even k} := by
  sorry

end OMA.S_oeis_a305579
