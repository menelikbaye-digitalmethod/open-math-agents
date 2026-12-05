import Mathlib

/-!
# OEIS A385194: doubling and digit reversal from 1 reach every n coprime to 33

Source: https://oeis.org/A385194 (OEIS Foundation, CC BY-SA 4.0).

Entry: minimum number of steps to reach n by repeated doubling and/or digit reversal starting
from 1, or -1 if n cannot be reached (offset 1, data 0, 1, -1, 2, 37, -1, 29, 3, ...). Leading
zeros are dropped after reversal; for example, the reversal of 120 is 21.

Conjecture (from the entry): a(n) > -1 for all n not divisible by 3 or 11, that is, every such
n can be reached from 1.

Formalization notes:
* `reverse x` reads the decimal digits of x in the opposite order; `Nat.digits 10` lists the
  digits from the least significant one, so trailing zeros of x become leading zeros and vanish.
* One step goes from x to 2 * x or to `reverse x`; reachability is the reflexive transitive
  closure of this step relation, so a(n) > -1 exactly when n is reachable from 1.
-/

namespace OMA.S_oeis_a385194

/-- The decimal digit reversal of `x` (leading zeros dropped). -/
def reverse (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

/-- One step of the process: doubling or digit reversal. -/
def Step (x y : ℕ) : Prop := y = 2 * x ∨ y = reverse x

/-- Every n ≥ 1 divisible by neither 3 nor 11 is reached from 1 by doublings and reversals. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → ¬ 11 ∣ n → Relation.ReflTransGen Step 1 n := by
  sorry

end OMA.S_oeis_a385194
