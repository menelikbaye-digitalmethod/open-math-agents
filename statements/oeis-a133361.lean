import Mathlib

/-!
# OEIS A133361: multiply by 9 and reverse the digits

Source: https://oeis.org/A133361 (OEIS Foundation, CC BY-SA 4.0).

Entry: Multiply by 9 and reverse. a(n) = reverse(9*a(n-1)) where a(1) = 1 (offset 1, data
1, 9, 18, 261, 9432, ...).

Conjecture (Vaclav Kotesovec, Jan 03 2020): a(n)^(1/n) tends to 10.

Formalization notes:
* reverse(m) is the number whose decimal digits are those of m in reverse order
  (leading zeros dropped): `Nat.ofDigits 10 (Nat.digits 10 m).reverse`.
* `a 0 = 0` is a filler value outside the offset; it does not affect the limit.
* a(n)^(1/n) is the real power `(a n : ℝ) ^ (1 / (n : ℝ))`.
-/

namespace OMA.S_oeis_a133361

open Filter Topology

/-- The decimal digit reversal of m. -/
def reverse (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- A133361(n) for n ≥ 1 (with the filler value a 0 = 0). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => reverse (9 * a (n + 1))

/-- Kotesovec's conjecture: a(n)^(1/n) → 10. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 10) := by
  sorry

end OMA.S_oeis_a133361
