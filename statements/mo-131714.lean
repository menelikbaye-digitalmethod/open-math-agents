import Mathlib
/-! # Category of elements as a coend, and the right adjoint of X//G
https://mathoverflow.net/questions/131714 -/
namespace OMA.S_mo_131714
open CategoryTheory
universe u
variable {C : Type u} [SmallCategory C]
/-- Insert the copy of the weight J(c) = c/C indexed by x. -/
def insert (F : C ⥤ Type u) {c : C} (x : F.obj c) : Under c ⥤ F.Elements where
  obj a := ⟨a.right, F.map a.hom x⟩
  map {a b} f := ⟨f.right, by rw [← F.map_comp_apply, Under.w f]⟩
/-- The coend universal property. Compatible families are the natural maps
F → K(D), where K(D)(c) is the set of functors from c/C to D. -/
theorem main : ∀ (F : C ⥤ Type u) (D : Type u) [SmallCategory D]
    (T : ∀ c, F.obj c → (Under c ⥤ D)),
    (∀ {c d} (f : c ⟶ d) x, T d (F.map f x) = Under.map f ⋙ T c x) →
    ∃! H : F.Elements ⥤ D, ∀ c x, insert F x ⋙ H = T c x := by sorry
end OMA.S_mo_131714
