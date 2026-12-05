import Mathlib

/-!
# An elegant formulation for typed sets

Source: https://mathoverflow.net/questions/34750
Credit: @marcusbuffett
-/

namespace OMA.S_mo_34750

open scoped BigOperators

open CategoryTheory

/-- Sets with a label on each element, with maps allowed to increase labels.
The forgetful functor creates limits and colimits whenever the label poset
has the respective indexed infima and suprema. -/
theorem main : ∀ {T : Type*} [PartialOrder T] {J : Type*} [CategoryTheory.Category J]
    (X : CategoryTheory.Functor J (Type _)) (label : ∀ j, X.obj j → T)
    (monotone_map : ∀ {i j : J} (f : i ⟶ j) (x : X.obj i),
      label i x ≤ label j (X.map f x)),
    (∀ (c : CategoryTheory.Limits.Cone X) (_ : CategoryTheory.Limits.IsLimit c),
      (∀ x : c.pt, ∃ t, IsGLB (Set.range fun j => label j (c.π.app j x)) t) →
      ∃ l : c.pt → T,
        (∀ j x, l x ≤ label j (c.π.app j x)) ∧
        ∀ (s : CategoryTheory.Limits.Cone X) (ls : s.pt → T),
          (∀ j x, ls x ≤ label j (s.π.app j x)) →
          ∃! f : s.pt → c.pt,
            (∀ j x, c.π.app j (f x) = s.π.app j x) ∧
            ∀ x, ls x ≤ l (f x)) ∧
    (∀ (c : CategoryTheory.Limits.Cocone X) (_ : CategoryTheory.Limits.IsColimit c),
      (∀ x : c.pt, ∃ t, IsLUB {a | ∃ (j : J) (y : X.obj j),
        c.ι.app j y = x ∧ label j y = a} t) →
      ∃ l : c.pt → T,
        (∀ j y, label j y ≤ l (c.ι.app j y)) ∧
        ∀ (s : CategoryTheory.Limits.Cocone X) (ls : s.pt → T),
          (∀ j y, label j y ≤ ls (s.ι.app j y)) →
          ∃! f : c.pt → s.pt,
            (∀ j y, f (c.ι.app j y) = s.ι.app j y) ∧
            ∀ x, l x ≤ ls (f x)) := by
  sorry

end OMA.S_mo_34750
