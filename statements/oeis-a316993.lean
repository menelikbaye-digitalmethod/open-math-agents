import Mathlib

/-!
# OEIS A316993: binary partial sums starting with the binary expansion of the last term

Source: https://oeis.org/A316993
Credit: Sudharsan Rajendiran

A316993 (offset 1): the lexicographically earliest sequence of distinct positive terms such that
`a(1) = 2` and, for any `n > 0`, the binary representation of `Sum_{k=1..n} a(k)` starts with the
binary representation of `a(n)`. The OEIS entry conjectures that the sequence is infinite and that
it is a permutation of the natural numbers.

Conventions: the sequence is built greedily (as in the entry's program): each term is the least
positive integer not used before for which the new partial sum has the required binary prefix; it
is the `sInf` of the set of admissible values, which is `0` if that set is empty (the sequence
terminates there). The binary representation of `m` is `(Nat.digits 2 m).reverse` (most significant
digit first) and starts with that of `x` when it has it as a prefix (`<+:`). `terms k` lists the
first `k + 1` terms, newest first, and `a n` is the head of `terms (n - 1)` for `n ≥ 1`; `a 0 = 0` is
a placeholder outside the offset. Infinite is stated as `∀ n ≥ 1, a n ≠ 0` (the greedy step never
fails), and a permutation of the positive integers as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a316993

/-- The binary representation of `m`, most significant digit first. -/
def bin (m : ℕ) : List ℕ :=
  (Nat.digits 2 m).reverse

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ bin x <+: bin (l.sum + x)}

/-- The first `k + 1` terms of A316993, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A316993(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧ Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a316993
