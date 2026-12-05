import Mathlib

/-!
# A219960: Numbers which do not reach zero under the repeated iteration x -> ceiling(sqrt(x)) * (ceiling(sqrt(x))^2 - x).

Source: https://oeis.org/A219960
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A219960 (Carl R. White, Dec 02 2012), Conjecture #1:
Conjecture #1: All numbers under the iteration reach 0 or, like the elements of this sequence,
reach a finite loop, and none expand indefinitely to infinity.

Conventions:
* The sequence has offset 1 (data 366, 680, 691, 1026, 1136, 1298, 1323, 1417, 1464, 1583, 1604,
  1702, ...).
* The map is g(x) = c * (c^2 - x) with c = ceiling(sqrt(x)), computed as `Nat.sqrt x` if x is a
  perfect square and `Nat.sqrt x + 1` otherwise (helper `csqrt`); the subtraction is not truncated
  since c^2 >= x. Reaching 0 or a finite loop means that the orbit takes only finitely many
  values; for an orbit of natural numbers this is the same as being bounded, which is what is
  stated: every orbit g^[k](n), k >= 0, is bounded.
-/

namespace OMA.S_oeis_a219960

/-- ceiling(sqrt(x)). -/
def csqrt (x : ℕ) : ℕ := if Nat.sqrt x * Nat.sqrt x = x then Nat.sqrt x else Nat.sqrt x + 1

/-- x -> ceiling(sqrt(x)) * (ceiling(sqrt(x))^2 - x). -/
def g (x : ℕ) : ℕ := csqrt x * (csqrt x ^ 2 - x)

/-- The conjecture recorded in A219960. -/
theorem main : ∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  sorry

end OMA.S_oeis_a219960
