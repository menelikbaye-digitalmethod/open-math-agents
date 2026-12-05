import Mathlib

/-!
# OEIS A113459: least start of an arithmetic progression of numbers with one prime signature

Source: https://oeis.org/A113459 (OEIS Foundation, CC BY-SA 4.0). See also A113460 and A007918.

`a(n)` is the least number that begins an arithmetic progression of `n` numbers with the same
prime signature (offset 1). Data: 1, 2, 3, 5, 5, 7, 7, 11, 11, 11, 11, 13.

Conjecture (David Wasserman, Jan 08 2006, in the entry): for `n > 1`, `a(n) = A007918(n)`, the
least prime `≥ n`. N. J. A. Sloane comments in the entry that he expects it to fail for large `n`;
it is stated here as conjectured.

Conventions.
* Numbers are positive integers: with `a(1) = 1` in the data, `0` is not a number here.
* An arithmetic progression of `n` numbers is `s, s + d, …, s + (n - 1) d` with common difference
  `d ≥ 1`.
* The prime signature of `m` is the multiset of the exponents in the prime factorization of `m`;
  `1` has the empty signature.
* `a(n)` is the infimum of the admissible starting values. For every `n` this set is nonempty
  (there are arbitrarily long arithmetic progressions of primes), so the infimum is its least
  element.
* Checked numerically outside Lean: with these conventions `a(1), …, a(7)` agree with the data.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_oeis_a113459

/-- The prime signature of `m`: the multiset of the exponents in its prime factorization. -/
noncomputable def signature (m : ℕ) : Multiset ℕ :=
  m.primeFactors.val.map (fun p => m.factorization p)

/-- `s` begins an arithmetic progression of `n` positive numbers, with a common difference
`d ≥ 1`, all of whose terms have the same prime signature. -/
def Begins (n s : ℕ) : Prop :=
  1 ≤ s ∧ ∃ d : ℕ, 1 ≤ d ∧ ∀ i < n, signature (s + i * d) = signature s

/-- A113459: the least number that begins such a progression of `n` numbers. -/
noncomputable def a (n : ℕ) : ℕ := sInf {s : ℕ | Begins n s}

/-- A007918: the least prime `≥ n`. -/
noncomputable def leastPrimeGe (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ n ≤ p}

/-- Wasserman's conjecture in A113459: for `n > 1`, `a(n)` is the least prime `≥ n`. -/
theorem main : ∀ n : ℕ, 1 < n → a n = leastPrimeGe n := by
  sorry

end OMA.S_oeis_a113459
