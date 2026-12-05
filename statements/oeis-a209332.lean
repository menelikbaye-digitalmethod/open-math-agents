import Mathlib

/-!
# OEIS A209332: least k such that n <+> k is prime (Hamming operation of A206853)

Source: https://oeis.org/A209332
Credit: Sudharsan Rajendiran

For naturals `a, b`, A206853 defines `a <+> b` as the least `c ≥ a` such that the Hamming distance
between the binary expansions of `a` and `c` is `b`. A209332(n) (offset 1) is the minimal positive
`k` such that `n <+> k` is prime, or 0 if no such `k` exists. Vladimir Shevelev conjectured
(Mar 2012) that for even `n`, `a(n) > 0`, i.e. some `n <+> k` with `k ≥ 1` is prime.

Conventions: the Hamming distance of `a` and `c` is the number of 1 bits of `a XOR c`, computed as
the base-2 digit sum of `a ^^^ c`. `a <+> b` is the `sInf` of the set of admissible `c` (this set is
always nonempty). The conjecture is stated for even `n ≥ 1` as the existence of such a `k`.
-/

namespace OMA.S_oeis_a209332

/-- The Hamming distance of the binary expansions of `a` and `c`. -/
def hamming (a c : ℕ) : ℕ :=
  (Nat.digits 2 (a ^^^ c)).sum

/-- `a <+> b` (A206853): the least `c ≥ a` with Hamming distance `b` from `a`. -/
noncomputable def hop (a b : ℕ) : ℕ :=
  sInf {c : ℕ | a ≤ c ∧ hamming a c = b}

theorem main : ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ, 0 < k ∧ (hop n k).Prime := by
  sorry

end OMA.S_oeis_a209332
