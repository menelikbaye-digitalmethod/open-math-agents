import Mathlib

/-!
# OEIS A253261: Odd Brazilian squares

Source: https://oeis.org/A253261
Credit: Sudharsan Rajendiran

A253261 lists the odd squares that are Brazilian numbers (data: 81, 121, 225, 441, 625, ...).
A number `n` is Brazilian (A125134) if there is a base `b` with `1 < b < n - 1` in which `n` is a
repdigit. The entry comments that 121 is believed to be the only Brazilian number of the form `p^2`
with `p` prime, and R. J. Mathar (Jul 25 2015) notes that this conjectures that the 1 and the 121
are the only difference with respect to A062532 (odd nonprimes squared). That is: for odd `m`,
`m^2` is Brazilian iff `m` is an odd nonprime other than `1`, or `m = 11`.

Conventions: `n` is a repdigit in base `b` when all its base-`b` digits (`Nat.digits b n`) are
equal; since `b < n`, there are at least two digits. Nonprime means `¬ m.Prime`, and `1`, the
first odd nonprime, is excluded as in the comment.
-/

namespace OMA.S_oeis_a253261

/-- `n` is Brazilian: a repdigit in some base `b` with `1 < b < n - 1`. -/
def IsBrazilian (n : ℕ) : Prop :=
  ∃ b : ℕ, 1 < b ∧ b < n - 1 ∧ ∃ d : ℕ, ∀ x ∈ Nat.digits b n, x = d

theorem main : ∀ m : ℕ, Odd m → (IsBrazilian (m ^ 2) ↔ (m ≠ 1 ∧ ¬ m.Prime) ∨ m = 11) := by
  sorry

end OMA.S_oeis_a253261
