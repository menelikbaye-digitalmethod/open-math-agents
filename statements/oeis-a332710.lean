import Mathlib

/-!
# OEIS A332710: the minimum value in each row of the ménage triangle A332709 is A258664

Source: https://oeis.org/A332710
Credit: @kristianstoyl

A332710 (Peter Kagey; offset 3): "Maximum value in n-th row of A332709." Its comment:

> Conjecture: the corresponding sequence for the minimum value in n-th row of A332709 is A258664.

A332709 (offset 3): "Triangle T(n,k) read by rows where T(n,k) is the number of ménage permutations
that map 1 to k, with 3 <= k <= n." A ménage permutation of {1..n} is a permutation `π` with
`π(i) ≠ i` and `π(i) ≠ i + 1 (mod n)` for all `i` (the example of the entry: for n = 5, k = 3 the
four permutations include 31524 and 34512).

A258664 (offset 1; data 0, 0, 1, 1, 4, 20, 115, 787, 6184, 54888, ...): the ménage problem with a
known mathematician who takes the chair 3 seats clockwise from his wife's chair.

## Conventions

* `T n k` is in one-based notation, exactly as in the merged statement `oeis-a332709` of this
  repository (there called `entry`): for `n = N + 1`, `k = k' + 1` it counts the permutations `π` of
  `Fin (N + 1)` with `π 0 = k'`, `π i ≠ i` and `π i ≠ i + 1` (`finRotate`) for all `i`.
* `b n` is A258664(n), defined by the formula of that entry (Shevelev and Moses),
  `a(n) = Sum_{0<=k<=n-1} (-1)^k*(n-k-1)! * Sum_{max(k-n+2, 0)<=j<=min(k,1)} binomial(2-j, j)*binomial(2*n-k+j-4, k-j)`,
  verbatim as in the merged statement `oeis-a258664` of this repository. Natural-number subtraction
  is used for `max(k-n+2, 0)` and for the top argument of the second binomial; for `n ≥ 3` every top
  argument in the summation range is nonnegative.
* "The minimum value in the n-th row is A258664(n)" is `IsLeast` of the set of the values
  `T(n,k)`, `3 ≤ k ≤ n`, for every `n ≥ 3` (the offset of A332709 and A332710). Values are compared
  in `ℤ`.

## Checks (done in Python with exact integers, not in Lean)

* `T` by brute force over all permutations reproduces rows 3..9 of A332709
  (1; 1,1; 4,5,4; 20,20,20,20; 115,116,117,116,115; ...), and the formula of A332709 reproduces
  rows 3..10.
* The formula `b` reproduces all 24 listed terms of A258664.
* The row minimum equals `b n` for `3 ≤ n ≤ 24` (rows computed with the formula of A332709).
-/

namespace OMA.S_oeis_a332710

/-- `T(n,k)` of A332709: the number of ménage permutations of `{1..n}` that map 1 to `k`. -/
noncomputable def T : ℕ → ℕ → ℕ
  | N + 1, k + 1 => Nat.card {π : Equiv.Perm (Fin (N + 1)) //
      (π 0).val = k ∧ ∀ i, π i ≠ i ∧ π i ≠ finRotate (N + 1) i}
  | _, _ => 0

/-- A258664(n), by the formula of that entry. -/
def b (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * ((n - k - 1).factorial : ℤ) *
    ∑ j ∈ Finset.Icc (k + 2 - n) (min k 1),
      ((Nat.choose (2 - j) j : ℤ) * (Nat.choose (2 * n + j - (k + 4)) (k - j) : ℤ))

/-- Conjecture in A332710: the minimum value in the n-th row of A332709 is A258664(n). -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    IsLeast {v : ℤ | ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ v = (T n k : ℤ)} (b n) := by
  sorry

end OMA.S_oeis_a332710
