import Mathlib

namespace OMA.S_mo_467372

open CategoryTheory Opposite

abbrev Bidegree := SimplexCategory × SimplexCategory

theorem main :
    ∀ (T : Bidegreeᵒᵖ ⥤ TopCat.{u}) (b : Bidegree),
      (∀ (j k : Bidegree) (f : b ⟶ j) (a : j ⟶ k),
        T.map (f ≫ a).op = T.map a.op ≫ T.map f.op) ∧
      ∀ (Y : TopCat.{u}) (d : ∀ j : Bidegree, (b ⟶ j) → (T.obj (op j) ⟶ Y)),
        (∀ (j k : Bidegree) (f : b ⟶ j) (a : j ⟶ k),
          d k (f ≫ a) = T.map a.op ≫ d j f) →
        ∃! h : T.obj (op b) ⟶ Y, ∀ (j : Bidegree) (f : b ⟶ j),
          (T.map f.op ≫ h : T.obj (op j) ⟶ Y) = d j f := by
  sorry

end OMA.S_mo_467372
