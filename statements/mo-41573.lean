import Mathlib

/-!
# The Baire category theorem for the real line

The question collects proofs that the real line is not meager, the Baire category theorem for `ℝ`.
Formalized here: that theorem in its intersection form: the intersection of countably many dense
open subsets of `ℝ` is dense.

Source: https://mathoverflow.net/questions/41573
-/

namespace OMA.S_mo_41573

theorem main : ∀ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → Dense (⋂ n, U n) := by
  sorry

end OMA.S_mo_41573
