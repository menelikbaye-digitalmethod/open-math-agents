import Mathlib

/-!
# OEIS A393438: half the smallest even number missing from A390314 after its n-th term

Source: https://oeis.org/A393438
Credit: Sudharsan Rajendiran

A390314: `b(1) = 1`; for `n > 1`, `b(n)` is the smallest unused number such that the sum
`b(1) + ... + b(n)` is coprime to the product `b(1) * ... * b(n)`. A393438(n) is `x/2`, where `x` is
the smallest even number missing from A390314 after `b(n)` has been found. The entry A393438 records
the conjecture that every even number will appear in A390314 (equivalently, A393438 is unbounded).
We state: every positive even number occurs in A390314.

Conventions: numbers are positive integers; `pre n` is the list `[b(1), ..., b(n+1)]` and the
greedy step takes the least positive `m` not in the list with `gcd(sum + m, product * m) = 1`
(this reproduces the listed data). `b 0 = 0` is a junk value
(offset 1).
-/

namespace OMA.S_oeis_a393438

/-- The next term of A390314 after the list `L` of terms so far. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime (L.sum + m) (L.prod * m)}

/-- `pre n = [b(1), ..., b(n+1)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pre n ++ [next (pre n)]

/-- A390314(n) for `n ≥ 1` (junk value `0` at `n = 0`). -/
noncomputable def b (n : ℕ) : ℕ :=
  if n = 0 then 0 else (pre n).getD (n - 1) 0

theorem main : ∀ m : ℕ, 0 < m → Even m → ∃ n : ℕ, 1 ≤ n ∧ b n = m := by
  sorry

end OMA.S_oeis_a393438
