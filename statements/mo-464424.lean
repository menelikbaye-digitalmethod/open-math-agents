import Mathlib

/-!
# Are there Dedekind-infinite amorphous sets?
Source: https://mathoverflow.net/questions/464424
A Dedekind-infinite type admits a partition into two infinite subsets.
-/

namespace OMA.S_mo_464424

theorem main : ∀ {A : Type*} (f : A → A), Function.Injective f →
    ¬ Function.Surjective f → ∃ s : Set A, s.Infinite ∧ sᶜ.Infinite := by
  sorry

end OMA.S_mo_464424
