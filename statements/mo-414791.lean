import Mathlib

/-!
# `w^4 + x^4 + y^2 + z^2` over a number field

Source: https://mathoverflow.net/questions/414791
Credit: @jarrettbranch

Siegel proved that in any number field `K` every totally nonnegative element is a sum of four
squares. Z.-W. Sun conjectures: *Conjecture 1. Let `K` be any number field. Then each
`a ∈ K_{≥0}` can be written as `w^4 + x^4 + y^2 + z^2` with `w, x, y, z ∈ K`.* and *Conjecture 2.
Each `n ∈ ℕ` can be written as `w^4 + (x^4 + y^2 + z^2)/3^4` with `w, x, y, z ∈ ℕ`.*

Conventions:
* `K_{≥0}` is the set of `a ∈ K` with `σ a ≥ 0` for every real embedding `σ : K →+* ℝ` (complex
  embeddings impose nothing, as for Siegel's theorem).
* Conjecture 2 is stated in the equivalent form `81 n = 81 w^4 + x^4 + y^2 + z^2`.
* `main` states both conjectures, for number fields on any type.
-/

namespace OMA.S_mo_414791

/-- Conjectures 1 and 2 of mo-414791. -/
theorem main :
    (∀ (K : Type) [Field K] [NumberField K] (a : K), (∀ σ : K →+* ℝ, 0 ≤ σ a) →
      ∃ w x y z : K, a = w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2) ∧
    (∀ n : ℕ, ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2) := by
  sorry

end OMA.S_mo_414791
