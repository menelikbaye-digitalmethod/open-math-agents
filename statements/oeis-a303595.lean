import Mathlib

/-!
# OEIS A303595: index of the n-th prime in A294994, or -1 if that prime is missing

Source: https://oeis.org/A303595
Credit: Sudharsan Rajendiran

A294994 begins with 2; thereafter each term is the least prime not already in the sequence whose
binary expansion has Hamming distance at most 2 from the binary expansion of the previous term.
A303595(n) is the index of the n-th prime in A294994, or -1 if that prime never appears.
N. J. A. Sloane (May 2018) conjectured that A303595 is a permutation of the positive integers.
We state: A303595 maps `{n | n ≥ 1}` bijectively onto `{z : ℤ | z ≥ 1}`.

Conventions: the Hamming distance of `p` and `q` is the number of 1 bits of `p xor q` (binary
expansions padded with leading zeros). A294994 is indexed from 1 and the primes are indexed from 1
(`prime 1 = 2`), as in OEIS.
-/

namespace OMA.S_oeis_a303595

/-- Hamming distance between the binary expansions of `p` and `q`. -/
def hamming (p q : ℕ) : ℕ := (Nat.digits 2 (p ^^^ q)).sum

/-- The next term after the list `l` (newest term first): the least prime not in `l` at Hamming
distance at most 2 from the newest term. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ∉ l ∧ hamming p (l.headD 0) ≤ 2}

/-- `terms k` is `[A294994(k+1), ..., A294994(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A294994(n) for `n ≥ 1`. -/
noncomputable def A294994 (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The `n`-th prime, `n ≥ 1` (`prime 1 = 2`). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

open Classical in
/-- A303595(n): the index of the `n`-th prime in A294994, or `-1` if it does not appear. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ i, 1 ≤ i ∧ A294994 i = prime n then (Nat.find h : ℤ) else -1

/-- Conjecture (Sloane): A303595 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {z : ℤ | 1 ≤ z} := by
  sorry

end OMA.S_oeis_a303595
