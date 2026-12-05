import Mathlib

/-!
# OEIS A358444: permutation conjecture

Source: https://oeis.org/A358444
Credit: @max-otc

Claim: a(1)=1, a(2)=2, and for n > 2, a(n) is the smallest positive integer not yet used that shares a common factor (> 1) with a(n-2)^2 + a(n-1)^2. The conjecture is that a is a permutation of the positive integers.
Conventions: offset 1; stated as `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`. The value a 0 is a junk value and is not constrained.
-/

namespace OMA.S_oeis_a358444

/-- `build k` is the list of the first `k+2` terms, newest first. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 =>
    match build k with
    | x :: y :: t =>
      sInf {m : ℕ | 0 < m ∧ m ∉ (x :: y :: t) ∧ 1 < Nat.gcd m (y ^ 2 + x ^ 2)} :: x :: y :: t
    | l => l

/-- The sequence A358444 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := ((build n).reverse).getD (n - 1) 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a358444
