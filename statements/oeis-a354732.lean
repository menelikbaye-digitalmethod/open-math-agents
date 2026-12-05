import Mathlib

/-!
# OEIS A354732: earliest sequence with exactly one non-coprime pair in every run of four terms

Source: https://oeis.org/A354732
Credit: Sudharsan Rajendiran

A354732 (offset 1) is the lexicographically earliest infinite sequence of distinct positive integers
such that in any run of four consecutive terms there is only one pair of terms which share a prime
divisor, the other pairs being coprime. The entry conjectures that the sequence is a permutation of
the positive integers in which the primes appear in their natural order. We state both claims as a
conjunction.

Conventions: the sequence is built greedily: each new term is the least positive integer not used
before such that, once at least three terms precede it, the window formed by it and the three
preceding terms has exactly one pair `(x, y)` with `gcd x y > 1`. The admissible set is always
nonempty (a large prime, or a large prime times a prime factor of a suitable earlier term, works),
so the greedy choice never gets stuck and therefore gives the lexicographically earliest infinite
sequence; this reproduces the first 300 terms of the b-file (`1, 2, 3, 4, 5, 8, 7, 6, 11, ...`).
`terms k` lists the first `k` terms, newest first, and `a n` is the head of `terms n` (`a 0 = 0`
is a placeholder outside the offset). A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a354732

/-- The number of pairs of positions `i < j` in the window `w` (of length 4) whose entries share a
prime divisor. -/
def badPairs (w : List ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
    (fun p => p.1 < p.2 ∧ 1 < Nat.gcd (w.getD p.1 0) (w.getD p.2 0))).card

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length → badPairs (m :: l.take 3) = 1)}

/-- The first `k` terms of A354732, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => next (terms k) :: terms k

/-- A354732(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

/-- Conjecture: A354732 is a permutation of the positive integers, and its primes appear in
increasing order. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a354732
