import Mathlib

/-!
# OEIS A287877: fixed point reached by iterating the powertrain map

Source: https://oeis.org/A287877
Credit: Sudharsan Rajendiran

A287877(n) is the fixed point eventually reached when starting with `n` and repeatedly applying the
powertrain map `x ↦ A133500(x)`, or -1 if no fixed point is reached. Here, if `abcd...` is the
decimal expansion of `x`, then `A133500(x) = a^b * c^d * ...`, ending in a base (a single factor)
when the number of digits is odd, with `0^0 = 1` and `A133500(0) = 0`. The OEIS entry states two
conjectures: a fixed point is always reached (so `-1` never occurs), and the only fixed points of
the powertrain map are 0 through 9, 2592 and 24547284284866560000000000 (see A135385).

Conventions: the digits are read from the most significant one (`(Nat.digits 10 x).reverse`);
Lean's `0 ^ 0 = 1` matches the OEIS convention. Reaching a fixed point from `n` means that some
iterate `f^[m] n` is a fixed point of `f`.
-/

namespace OMA.S_oeis_a287877

/-- The powertrain product of a digit list (most significant digit first):
`[a, b, c, d, ...] ↦ a^b * c^d * ...`, a final unpaired digit being a plain factor. -/
def pt : List ℕ → ℕ
  | [] => 1
  | [a] => a
  | a :: b :: t => a ^ b * pt t

/-- A133500: the powertrain map, with `A133500(0) = 0`. -/
def f (x : ℕ) : ℕ :=
  if x = 0 then 0 else pt (Nat.digits 10 x).reverse

theorem main :
    (∀ n : ℕ, ∃ m : ℕ, f (f^[m] n) = f^[m] n) ∧
      ∀ x : ℕ, f x = x ↔ x ≤ 9 ∨ x = 2592 ∨ x = 24547284284866560000000000 := by
  sorry

end OMA.S_oeis_a287877
