import Mathlib

/-!
# OEIS A255833: inverse of A166133 (smallest unused divisor of a(n)^2 - 1)

Source: https://oeis.org/A255833
Credit: Sudharsan Rajendiran

A255833(n) is the index `i` such that `A166133(i) = n`, or `0` if no such `i` exists. Here A166133
(offset 1) is: after the initial terms `1, 2, 4`, `a(n+1)` is the smallest divisor of `a(n)^2 - 1`
that has not yet appeared in the sequence. A166133 is conjectured to be a permutation of the
positive integers, in which case A255833 is its inverse permutation (M. F. Hasler, Apr 01 2015).
We state the underlying conjecture: A166133 is a bijection from `{n ≥ 1}` onto `{m ≥ 1}`
(equivalently, A255833 never takes the value `0` and is the inverse permutation).

Conventions: `terms k` is the list `[A166133(k+3), ..., A166133(1)]` (newest first); the next term
is `sInf {m | 0 < m ∧ m ∉ l ∧ m ∣ p^2 - 1}` with `p` the head of `l` (here `p ≥ 2`, so
`p^2 - 1 ≥ 3`). `A166133 n` for `n ≥ 1` is the element at position `n - 1` of the reversed list
`terms (n - 1)`; the value at `0` is junk.
-/

namespace OMA.S_oeis_a255833

/-- The next term of A166133 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ m ∣ l.headD 0 ^ 2 - 1}

/-- `terms k = [A166133(k+3), ..., A166133(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A166133(n) for `n ≥ 1`. -/
noncomputable def A166133 (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn A166133 {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a255833
