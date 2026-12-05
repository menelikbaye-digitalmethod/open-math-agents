import Mathlib

/-!
# A163873: values of a(n) = n - a(a(n-2)) occur once or three times

Source: https://oeis.org/A163873 (OEIS A163873, a(n) = n - a(a(n-2)) with a(0) = a(1) = 0; comments
on the family a(n) = n - a(a(n-k)))

> A very near generalization of the Hofstadter G-sequence A005206 since it is part of the following
> family of sequences (which would give for k=1 the original G-sequence):
> a(n) = n - a(a(n-k)) with a(0)=a(1)=...=a(k-1)=0 with k=1,2,3,... (here k=2).
> Some things can be said about this family of sequences: Every a(n) occurs either exactly once or
> exactly k+1 times (except for the initial values which occur k times). A block of k+1 occurrences
> of the same number n is interrupted after the first one by the following k-1 elements: n+1, n+2,
> ..., n+k-1 (e.g., see from a(12) to a(15): 8, 9, 8, 8).

What is stated: the case k = 2 (the sequence of this entry) of the two structural claims above,
which the entry records without proof and on which its tree-structure conjecture (the recursive
constructs C and D) is built: the initial value 0 occurs exactly 2 times; every other value a(n)
occurs exactly once or exactly 3 times; and when a value v ≠ 0 occurs 3 times, its occurrences are at
positions p, p + 2, p + 3 for some p, with a(p + 1) = v + 1 (the block v, v + 1, v, v). This is a
special case: the claims for k ≠ 2 and the tree-structure conjecture itself are not stated here.

Conventions:
* Offset 0: `a 0 = a 1 = 0` and `a (n + 2) = (n + 2) - a (a n)`. Lean needs a termination proof
  for the nested call, so the inner argument is written `min (a n) (n + 1)`. Every value is a
  truncated difference `m - x ≤ m`, so `a n ≤ n` and `min (a n) (n + 1) = a n`: the clamp never acts
  and this is exactly the OEIS recursion (whose subtraction never goes below 0, since
  `a (a n) ≤ a n ≤ n`).
* "v occurs exactly c times" means that the set of indices `m` with `a m = v` has `Set.ncard`
  equal to c (`ncard` is 0 on infinite sets, so this also says the set is finite).
-/

namespace OMA.S_oeis_a163873

/-- OEIS A163873: `a(0) = a(1) = 0`, `a(n) = n - a(a(n-2))`. The `min` is never active (see the
module docstring); it only makes the nested recursion visibly terminating. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => n + 2 - a (min (a n) (n + 1))
termination_by n => n
decreasing_by
  · omega
  · omega

/-- The set of positions where the value `v` occurs. -/
def positions (v : ℕ) : Set ℕ := {m : ℕ | a m = v}

/-- The k = 2 case of the occurrence claims of the A163873 comments. -/
theorem main :
    (positions 0).ncard = 2 ∧
    (∀ n : ℕ, a n ≠ 0 → (positions (a n)).ncard = 1 ∨ (positions (a n)).ncard = 3) ∧
    (∀ v : ℕ, v ≠ 0 → (positions v).ncard = 3 →
      ∃ p : ℕ, positions v = {p, p + 2, p + 3} ∧ a (p + 1) = v + 1) := by
  sorry

end OMA.S_oeis_a163873
