import Mathlib

/-!
# A054414: a(n) = 1 + floor(n/(1-log(2)/log(3))).

Source: https://oeis.org/A054414
Credit: @jsnider3

Formalizes the conjecture recorded in the comment of A054414 (Mohammed Bouayoun, Apr 24 2006):
"N. J. A. Sloane conjectured that, for any integer n >= 15, 2^n always has a 0 in its ternary
expansion."

Conventions:
* `Nat.digits 3 m` is the list of base-3 digits of `m` (least significant first, no leading
  zeros), so "2^n has a 0 in its ternary expansion" is `0 ∈ Nat.digits 3 (2 ^ n)`.
* The range. Read literally, the comment's bound n >= 15 makes the claim false at n = 15:
  2^15 = 32768 = 1122221122 in base 3 has no digit 0. (formal-conjectures records the same fact
  as `Erdos406.erdos_406.variants.one_two`: 2^15 is the largest power of two whose ternary digits
  all lie in {1, 2}.) A direct check shows that the n with no 0 in the ternary expansion of 2^n
  below 2000 are exactly 0, 1, 2, 3, 4 and 15. The conjecture is therefore stated in its open
  form, for every n > 15, i.e. n >= 16. With the literal bound n >= 15 it would be refuted by
  n = 15 alone.
-/

namespace OMA.S_oeis_a054414

/-- The conjecture recorded in A054414: for every n > 15, 2^n has a 0 in its ternary expansion. -/
theorem main : ∀ n : ℕ, 16 ≤ n → 0 ∈ Nat.digits 3 (2 ^ n) := by
  sorry

end OMA.S_oeis_a054414
