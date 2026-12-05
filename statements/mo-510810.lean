import Mathlib

/-!
# A simple rule that visits all of `(ℤ/m)³` in one cycle

Source: https://mathoverflow.net/questions/510810
Credit: @petepp2

Work over `(ℤ/mℤ)³`. A step drops the first entry of `(a, b, c)` and appends `a` or `a + 1`,
depending only on the visible pair `(b, c)`: append `a` if `(b, c)` is marked, `a + 1` otherwise.
With `h = ⌊m/2⌋`, mark every cell with `0 ≤ b < h ≤ c < m` and the cells `(b, m - 1 - b)` with
`h < b < m`; if `m` is odd, unmark `(0, h)` and mark `(m - 1, h)` instead. Does the resulting
permutation `T_m` always consist of a single cycle of length `m³`, i.e. does iterating `T_m` from
`(0, 0, 0)` visit every triple?

We state the positive answer for every `m ≥ 1` (checked by the poser and by us for `m ≤ 40`).
Coordinates are compared through their representatives `0, …, m - 1`.
-/

namespace OMA.S_mo_510810

/-- The marking of the cell `(b, c)` (with `0 ≤ b, c < m`). -/
def marked (m b c : ℕ) : Prop :=
  if m % 2 = 1 ∧ b = 0 ∧ c = m / 2 then False
  else if m % 2 = 1 ∧ b = m - 1 ∧ c = m / 2 then True
  else (b < m / 2 ∧ m / 2 ≤ c ∧ c < m) ∨ (m / 2 < b ∧ b < m ∧ c = m - 1 - b)

instance (m b c : ℕ) : Decidable (marked m b c) := by unfold marked; infer_instance

/-- One step of the rule: `(a, b, c) ↦ (b, c, a)` if `(b, c)` is marked, else `(b, c, a + 1)`. -/
def step (m : ℕ) (t : ZMod m × ZMod m × ZMod m) : ZMod m × ZMod m × ZMod m :=
  if marked m t.2.1.val t.2.2.val then (t.2.1, t.2.2, t.1) else (t.2.1, t.2.2, t.1 + 1)

/-- MathOverflow 510810: for every `m ≥ 1`, iterating the rule from `(0, 0, 0)` reaches every
triple of `(ℤ/m)³` (so the permutation is a single `m³`-cycle). -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∀ x : ZMod m × ZMod m × ZMod m,
    ∃ k : ℕ, (step m)^[k] (0, 0, 0) = x := by
  sorry

end OMA.S_mo_510810
