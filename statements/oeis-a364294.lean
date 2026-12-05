import Mathlib

/-!
# OEIS A364294: k - A163511(k) for odd k where the difference is nonnegative

Source: https://oeis.org/A364294
Credit: Sudharsan Rajendiran

A364294 lists the differences `k - A163511(k)` for those odd `k` (in increasing order) with
`A163511(k) ≤ k`. Its first term `a(1) = 0` comes from `k = 3` (`A163511(3) = 3`; for `k = 1` the
difference is `1 - 2 < 0`). The entry conjectures that `a(1)` is the only zero in this sequence,
i.e. that `k = 3` is the only odd `k` with `k - A163511(k) = 0` (equivalently, that A007283 gives all
fixed points of `n ↦ A163511(n)`).

Conventions: A163511 is defined by the recurrence from its OEIS entry: `a(0) = 1`, `a(1) = 2`,
`a(2n) = 2 a(n)`, `a(2n+1) = A003961(a(n))`, where A003961 is the completely multiplicative prime
shift sending each prime `p` to the next prime (`Nat.nth Nat.Prime (Nat.primeCounting p)`).
We state: every odd `k` with `A163511(k) ≤ k` and `k - A163511(k) = 0` equals `3`.
-/

namespace OMA.S_oeis_a364294

/-- A003961: the prime shift, replacing each prime factor `p` of `n` by the next prime. -/
noncomputable def primeShift (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.primeCounting p) ^ e

/-- A163511 via its recurrence: `a(0) = 1`, `a(1) = 2`, `a(2n) = 2 a(n)`,
`a(2n+1) = A003961(a(n))`. -/
noncomputable def A163511 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    if (n + 2) % 2 = 0 then 2 * A163511 ((n + 2) / 2) else primeShift (A163511 ((n + 2) / 2))
decreasing_by all_goals omega

theorem main :
    ∀ k : ℕ, Odd k → A163511 k ≤ k → k - A163511 k = 0 → k = 3 := by
  sorry

end OMA.S_oeis_a364294
