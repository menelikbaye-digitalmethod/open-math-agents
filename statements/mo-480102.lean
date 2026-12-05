import Mathlib

/-!
# Independent multiplicative ranges for a product cutoff

Source: https://mathoverflow.net/questions/480102
Credit: @marcusbuffett
-/

namespace OMA.S_mo_480102

open scoped BigOperators

open Finset

/-- Put each positive integer in a multiplicative bin with a prescribed upper
endpoint. Discard bins crossing the product cutoff. The retained sum factors
coordinatewise and the error is confined to a multiplicative boundary strip. -/
theorem main : ∀ (k N M : ℕ) (c X : ℝ)
    (label : Fin N → Fin M) (upper : Fin M → ℝ)
    (w : Fin k → Fin N → ℝ),
    1 ≤ c →
    (∀ a, (a.val + 1 : ℝ) ≤ upper (label a) ∧ upper (label a) ≤ c * (a.val + 1 : ℝ)) →
    let x := fun a : Fin k → Fin N => ∏ i, ((a i).val + 1 : ℝ)
    let approx := ∑ b : Fin k → Fin M,
      if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0
    |(∑ a : Fin k → Fin N, if x a ≤ X then ∏ i, w i (a i) else 0) - approx| ≤
      ∑ a : Fin k → Fin N, if X < c ^ k * x a ∧ x a ≤ X then |∏ i, w i (a i)| else 0 := by
  sorry

end OMA.S_mo_480102
