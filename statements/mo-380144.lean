import Mathlib

/-!
The question asks about an injection from the power set of a set into the set that exists only
externally. This file states Cantor's theorem, which rules out such an injection internally: for
every type α, no map from the subsets of α to α is injective.

Source: https://mathoverflow.net/questions/380144
-/

namespace OMA.S_mo_380144

/-- Cantor's theorem: there is no injection from Set α into α. -/
theorem main : ∀ (α : Type) (f : Set α → α), ¬ Function.Injective f := by
  sorry

end OMA.S_mo_380144
