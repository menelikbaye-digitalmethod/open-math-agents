import Mathlib
/-! # Construction of models for true but unprovable formulas
https://mathoverflow.net/questions/422159

Use the finite-consequence criterion for unprovability (by first-order completeness).
The constructed countermodel is an ultraproduct of countermodels of finite fragments.
-/
namespace OMA.S_mo_422159
open FirstOrder FirstOrder.Language
universe u
theorem main : ∀ (L : FirstOrder.Language.{u,u}) (T : L.Theory) (φ : L.Sentence),
    (¬ ∃ s : Finset T, ∀ (A : Type u) [Nonempty A] [L.Structure A],
      (∀ a ∈ s, A ⊨ (a : L.Sentence)) → A ⊨ φ) →
    ∃ (M : Finset T → Type u) (_ : ∀ s, Nonempty (M s)) (_ : ∀ s, L.Structure (M s))
      (U : Ultrafilter (Finset T)),
      (Filter.Product U.toFilter M ⊨ T) ∧ ¬ Filter.Product U.toFilter M ⊨ φ := by sorry
end OMA.S_mo_422159
