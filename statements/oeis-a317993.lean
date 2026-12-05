import Mathlib

/-!
# OEIS A317993: moduli with isomorphic unit groups

Source: https://oeis.org/A317993
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of `k` such that `(ℤ/kℤ)ˣ` is isomorphic to `(ℤ/nℤ)ˣ`, the multiplicative
group of integers modulo `n` (offset 1: `2, 2, 3, 3, 2, 3, 4, 2, 4, …`; e.g. the solutions of
`(ℤ/kℤ)ˣ ≅ C_6` are `k = 7, 9, 14, 18`, so `a(7) = a(9) = a(14) = a(18) = 4`). The entry states
the conjecture: every number occurs in this sequence.

Conventions:
* `k` and `n` range over the positive integers; the unit group of `ℤ/kℤ` is `(ZMod k)ˣ`, and
  isomorphic means isomorphic as groups (`MulEquiv`). For each `n ≥ 1` there are finitely many
  such `k`, `n` itself among them, so `a(n) ≥ 1`.
* Every number means every positive integer `c` (the value `0` never occurs).
-/

namespace OMA.S_oeis_a317993

/-- A317993: the number of `k ≥ 1` with `(ℤ/kℤ)ˣ ≅ (ℤ/nℤ)ˣ`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {k : ℕ | 1 ≤ k ∧ Nonempty ((ZMod k)ˣ ≃* (ZMod n)ˣ)}.ncard

/-- The conjecture stated in the entry: every positive integer is a value of `a`. -/
theorem main : ∀ c : ℕ, 1 ≤ c → ∃ n : ℕ, 1 ≤ n ∧ a n = c := by
  sorry

end OMA.S_oeis_a317993
