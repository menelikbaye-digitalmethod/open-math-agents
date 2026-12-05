import Mathlib
/-! # How to construct “inaccessible hypernatural”?
https://mathoverflow.net/questions/302182

We use one ultrapower functor on all standard types. Transfer is stated uniformly for every nonempty first-order structure (in particular the membership structure on the superstructure over ℕ).
-/
namespace OMA.S_mo_302182
open Filter FirstOrder
universe u
abbrev I := Finset (ℕ → ℕ)
abbrev Star (D : Ultrafilter I) (X : Type*) := Germ (D : Filter I) X
def app {D : Ultrafilter I} : Star D (ℕ → ℕ) → Star D ℕ → Star D ℕ := Germ.map₂ (fun f n => f n)
theorem main : ∃ D : Ultrafilter I,
    (∀ (X : Type u) [Nonempty X] (L : FirstOrder.Language.{0,0}) [L.Structure X], ∃ _ : L.Structure (Star D X), ∃ e : L.ElementaryEmbedding X (Star D X), ∀ x, e x = Germ.const x) ∧
    ∃ f : Star D (ℕ → ℕ), app f (Germ.const 0) = Germ.const 1 ∧
    ∀ (g : ℕ → ℕ) (m n : Star D ℕ), m < n → Germ.map g (app f m) < app f n := by sorry
end OMA.S_mo_302182
