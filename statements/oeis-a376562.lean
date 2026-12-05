import Mathlib

/-!
# OEIS A376562: Second differences of consecutive non-perfect-powers

Source: https://oeis.org/A376562
Credit: Sudharsan Rajendiran

A007916 lists the non-perfect-powers `2, 3, 5, 6, 7, 10, ...` (numbers `≥ 2` that are not of the
form `m^k` with `k ≥ 2`), A375706 is its sequence of first differences and A376562 the sequence of
second differences. The entry (Robert Israel, Aug 2026) records the conjecture that the only case
where A375706 has two consecutive 2's is `A375706(19) = A375706(20) = 2` (from 24, 26, 28). We state
this conjecture.

Conventions: `c n` is the `n`-th non-perfect-power with offset 1, written `Nat.nth NPP (n - 1)`;
`d n = c (n+1) - c n` is A375706(n) for `n ≥ 1`.
-/

namespace OMA.S_oeis_a376562

/-- Non-perfect-powers (A007916): `n ≥ 2` with no representation `n = m^k`, `k ≥ 2`. -/
def NPP (n : ℕ) : Prop := 2 ≤ n ∧ ¬ ∃ m k : ℕ, 2 ≤ k ∧ n = m ^ k

/-- A007916(n), offset 1. -/
noncomputable def c (n : ℕ) : ℕ := Nat.nth NPP (n - 1)

/-- A375706(n) = A007916(n+1) - A007916(n). -/
noncomputable def d (n : ℕ) : ℕ := c (n + 1) - c n

theorem main : ∀ i : ℕ, 1 ≤ i → d i = 2 → d (i + 1) = 2 → i = 19 := by
  sorry

end OMA.S_oeis_a376562
