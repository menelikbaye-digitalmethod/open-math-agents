import Mathlib

/-!
# OEIS A358209: permutation conjecture

Source: https://oeis.org/A358209

Credit: @max-otc

Claim: a(1)=1, a(2)=2, and for n > 2, a(n) is the smallest positive integer not occurring earlier that shares a factor with Sum_{k=1..n-1} sigma(k). The conjecture is that a is a permutation of the positive integers.
Conventions: offset 1; the permutation claim is Set.BijOn a on {n | 1 ≤ n} to itself. a 0 is a junk value.
-/

namespace OMA.S_oeis_a358209

/-- Next term, given the list `l` of earlier terms (so `l.length = n-1`): the least positive
number not in `l` with a common factor greater than 1 with `∑_{k=1}^{n-1} σ(k)`. -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ l ∧
    1 < Nat.gcd x (∑ k ∈ Finset.Icc 1 l.length, ArithmeticFunction.sigma 1 k)}

/-- `L m` is the list of the first `m+2` terms. -/
noncomputable def L : ℕ → List ℕ
  | 0 => [1, 2]
  | m + 1 => L m ++ [nextTerm (L m)]

/-- The sequence A358209 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (L n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a358209
