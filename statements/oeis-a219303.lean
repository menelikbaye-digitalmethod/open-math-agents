import Mathlib

/-!
# A219303: Numbers which do not reach zero under the repeated iteration x -> floor(sqrt(x)) * (x - floor(sqrt(x))^2).

Source: https://oeis.org/A219303
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A219303 (Carl R. White, Nov 17 2012), Conjecture #1:
Conjecture #1: All numbers under the iteration reach 0 or, like the elements of this sequence,
reach a finite loop, and none expand indefinitely to infinity.

Conventions:
* The sequence has offset 1 (data 8, 14, 15, 18, 23, 28, 39, 51, 53, 65, 83, 139, ...).
* The map is g(x) = floor(sqrt(x)) * (x - floor(sqrt(x))^2) with floor(sqrt(x)) = `Nat.sqrt x`
  (the subtraction is not truncated since Nat.sqrt x ^ 2 <= x). Reaching 0 or a finite loop means
  that the orbit takes only finitely many values; for an orbit of natural numbers this is the same
  as being bounded, which is what is stated: every orbit g^[k](n), k >= 0, is bounded.
-/

namespace OMA.S_oeis_a219303

/-- x -> floor(sqrt(x)) * (x - floor(sqrt(x))^2). -/
def g (x : ℕ) : ℕ := Nat.sqrt x * (x - Nat.sqrt x ^ 2)

/-- The conjecture recorded in A219303. -/
theorem main : ∀ n : ℕ, ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  sorry

end OMA.S_oeis_a219303
