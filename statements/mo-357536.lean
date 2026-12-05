import Mathlib

/-!
# Binary row addition preserves a two-row span

For the two-row case of the matrix operation described in the question,
replacing the first binary row v by v+w while keeping w preserves the row
space. This formalizes the safety of that sparsification step, regardless
of whether it actually reduces the number of nonzero entries.

Source: https://mathoverflow.net/questions/357536
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_357536

theorem main : ∀ n : ℕ, ∀ v w : Fin n → ZMod 2,
    Submodule.span (ZMod 2) ({v, w} : Set (Fin n → ZMod 2)) =
      Submodule.span (ZMod 2) ({v + w, w} : Set (Fin n → ZMod 2)) := by sorry

end OMA.S_mo_357536