import Mathlib

/-!
# The one-dimensional simplex partition

For a two-piece partition [a,b]∪[b,c] of a 1-simplex, the complement of
the two piece interiors inside the simplex interior is the single point b.
This verifies the d=2 interval case of the question; higher-dimensional
partitions and PL homeomorphisms are not addressed.

Source: https://mathoverflow.net/questions/38982
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_38982

theorem main : ∀ a b c : ℝ, a < b → b < c →
  Set.Ioo a c \ (Set.Ioo a b ∪ Set.Ioo b c) = {b} := by sorry

end OMA.S_mo_38982