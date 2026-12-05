import Mathlib

/-!
# OEIS A256410: A256407 minus 1 (conjectured prime)

Source: https://oeis.org/A256410
Credit: Sudharsan Rajendiran

A166133 (offset 1): after the initial terms `1, 2, 4`, `a(n+1)` is the smallest divisor of
`a(n)^2 - 1` that has not yet appeared in the sequence. A256407 lists the numbers `n` such that
for some `m`, A166133(m) = n and A166133(m+1) = n^2 - 1, in increasing order, and A256410 subtracts 1
from these terms. The entry conjectures that every term of A256410 is prime. We state: for every
`m ≥ 1`, if A166133(m+1) = A166133(m)^2 - 1, then A166133(m) - 1 is prime.

Conventions: `terms k` is the list `[A166133(k+3), ..., A166133(1)]` (newest first); the next term
is `sInf {m | 0 < m ∧ m ∉ l ∧ m ∣ p^2 - 1}` with `p` the head of `l` (here `p ≥ 2`, so
`p^2 - 1 ≥ 3`). `A166133 n` for `n ≥ 1` is the element at position `n - 1` of the reversed list
`terms (n - 1)`; the value at `0` is junk and is never used.
-/

namespace OMA.S_oeis_a256410


/-- The next term of A166133 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ m ∣ l.headD 0 ^ 2 - 1}

/-- `terms k = [A166133(k+3), ..., A166133(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A166133(n) for `n ≥ 1`. -/
noncomputable def A166133 (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : ∀ m : ℕ, 1 ≤ m → A166133 (m + 1) = A166133 m ^ 2 - 1 →
    (A166133 m - 1).Prime := by
  sorry

end OMA.S_oeis_a256410
