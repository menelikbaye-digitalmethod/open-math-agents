import Mathlib

/-!
# A073842: a greedy root-or-power sequence is a rearrangement of the positive integers

Source: https://oeis.org/A073842

Name: a(1) = 1; for n>1, a(n) = the smallest positive integer root of n not included
earlier, if such a root exists, otherwise the smallest power of n not included earlier,
subject to a(n)<>n.

Conjecture (comment in the entry): "Conjectured to be a rearrangement of the natural
numbers." The entry adds (Franklin T. Adams-Watters, Jul 31 2006) that this is a
self-inverse permutation of the positive integers, as shown by the formula
a(m^(2^k)) = m^(2^(k+1)) for k even and m^(2^(k-1)) for k odd, m not a square.

Formalization notes.
* Offset 1. `a n` for `n ≥ 1` is the n-th term; `terms n` is the list `a(1), ..., a(n)`
  of earlier terms, and `next n used` picks a(n) from the list `used` of earlier terms.
* A root of `n` is a positive `r` with `r ^ j = n` for some `j`, and `r ≠ n` encodes the
  side condition a(n) <> n. For `n ≥ 2` every such `r` satisfies `2 ≤ r < n` and
  `j ≤ n`, so searching `r ≤ n` and `j ≤ n` loses nothing. `List.find?` over `range`
  returns the smallest candidate.
* A power of `n` other than `n` itself is `n ^ k` with `k ≥ 2` (`n ^ 0 = 1 = a(1)` is
  always used). Among `k = 2, ..., n + 1` there are `n` distinct powers and only `n - 1`
  earlier terms, so the bounded search always succeeds; the fallback `0` is unreachable.
* "Rearrangement of the natural numbers" (the data start at 1) is stated as: `a` maps
  positive integers to positive integers, and every positive integer is `a n` for
  exactly one positive `n`.
-/

namespace OMA.S_oeis_a073842

/-- The term a(n) for `n ≥ 1`, given the list `used` of the earlier terms. -/
def next (n : ℕ) (used : List ℕ) : ℕ :=
  if n = 1 then 1 else
  match (List.range (n + 1)).find? (fun r =>
      decide (1 ≤ r ∧ r ≠ n ∧ (∃ j < n + 1, r ^ j = n) ∧ r ∉ used)) with
  | some r => r
  | none =>
    match (List.range (n + 2)).find? (fun k => decide (2 ≤ k ∧ n ^ k ∉ used)) with
    | some k => n ^ k
    | none => 0

/-- The list `[a(1), ..., a(n)]`. -/
def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next (n + 1) (terms n)]

/-- A073842(n), for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := next n (terms (n - 1))

theorem main : (∀ n, 1 ≤ n → 1 ≤ a n) ∧ ∀ m, 1 ≤ m → ∃! n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a073842
