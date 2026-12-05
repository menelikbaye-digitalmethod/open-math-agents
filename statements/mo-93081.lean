import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Defs

/-!
# Set theory with selective ultrafilter

Source: https://mathoverflow.net/questions/93081
Credit: @yhay81

The question asks how to show that a generic ultrafilter on `ℕ`, added by forcing, is selective:
for every `f : ℕ → ℕ` some element of the ultrafilter is a set on which `f` is constant or
strictly monotonic. A comment (by Emil Jeřábek) explains that, forcing with `𝒫(ω)/fin`, for any
`f : ω → ω` from the ground model the set of infinite sets on which `f` is constant or
increasing is dense, and calls this a simple exercise.

That combinatorial density statement is stated here: for every `f : ℕ → ℕ` and every infinite
`A ⊆ ℕ` there is an infinite `B ⊆ A` on which `f` is constant or strictly increasing.

Not stated here: the forcing argument itself (genericity, the second-order models of the
question, distributivity of the forcing), and the construction of selective ultrafilters under CH.
-/

namespace OMA.S_mo_93081

/-- Every infinite set of naturals has an infinite subset on which `f` is constant or strictly
increasing. -/
theorem main :
    ∀ (f : ℕ → ℕ) (A : Set ℕ), A.Infinite →
      ∃ B ⊆ A, B.Infinite ∧ ((∃ c, ∀ x ∈ B, f x = c) ∨ StrictMonoOn f B) := by
  sorry

end OMA.S_mo_93081
