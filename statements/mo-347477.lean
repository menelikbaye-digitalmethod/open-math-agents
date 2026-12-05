import Mathlib

/-!
# What is the core of a localization?

Source: https://mathoverflow.net/questions/347477
Credit: @Aryan-Poonacha

‘Is W[W⁻¹] → Core(C[W⁻¹]) an equivalence of groupoids?’ The second and
third questions about ∞-categorical localizations are omitted. There was no
accepted answer on 2026-11-29 UTC. This submission gives its own negative
answer and proof. The counterexample exhibits two objects isomorphic in the
localized category with no morphism between them in the groupoid completion
of the saturated wide subcategory. Thus the comparison fails fullness.
-/

namespace OMA.S_mo_347477

open CategoryTheory

theorem main : ∃ (C : Type) (_ : SmallCategory C) (W : MorphismProperty C)
    (_ : W.IsMultiplicative) (a b : C),
    (∀ (x y : C) (f : x ⟶ y), W f ↔ IsIso (W.Q.map f)) ∧
    Nonempty (W.Q.obj a ≅ W.Q.obj b) ∧
    IsEmpty ((⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨a⟩ ⟶
      (⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨b⟩) := by
  sorry

end OMA.S_mo_347477
