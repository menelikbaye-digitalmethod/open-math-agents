import Mathlib

/-!
# Colimits of coalgebras with zero comultiplication

Source: https://mathoverflow.net/questions/414144
Credit: @marcusbuffett

The question asks which finite-dimensional conilpotent noncounital coalgebras
can be built from zero-comultiplication coalgebras by pushouts or arbitrary
small colimits. The first clause states that zero comultiplication is preserved
by all such colimits, including in full subcategories closed under taking the
kernel with zero comultiplication. The generated full subcategory consists of
the zero-comultiplication objects already in it. The second clause asks for
a counterexample with a nonzero comultiplication on a finite
dimensional space whose threefold comultiplication vanishes.
-/

namespace OMA.S_mo_414144

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

structure Noncounital (K : Type u) [Field K] where
  V : ModuleCat.{u} K
  delta : V →ₗ[K] V ⊗[K] V
  coassoc : (TensorProduct.assoc K V V V).toLinearMap.comp
      ((TensorProduct.map delta LinearMap.id).comp delta) =
    (TensorProduct.map LinearMap.id delta).comp delta

structure Hom {K : Type u} [Field K] (C D : Noncounital K) where
  linear : C.V →ₗ[K] D.V
  comm : D.delta.comp linear = (TensorProduct.map linear linear).comp C.delta

noncomputable instance {K : Type u} [Field K] : Category (Noncounital K) where
  Hom := Hom
  id C := ⟨LinearMap.id, by simp⟩
  comp f g := ⟨g.linear.comp f.linear, by
    rw [← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc, f.comm,
      ← LinearMap.comp_assoc, TensorProduct.map_comp]⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

noncomputable def trivialPart {K : Type u} [Field K] (C : Noncounital K) : Noncounital K :=
  ⟨ModuleCat.of K (LinearMap.ker C.delta), 0, by ext x <;> simp⟩

theorem main : ∀ (K : Type u) [Field K],
    (∀ (P : ObjectProperty (Noncounital K)),
      (∀ C, P C → P (trivialPart C)) →
      ∀ (J : Type u) [Category.{u} J] (F : J ⥤ P.FullSubcategory) (c : Cocone F),
        IsColimit c → (∀ j, (F.obj j).obj.delta = 0) → c.pt.obj.delta = 0) ∧
    (∃ C : Noncounital K, FiniteDimensional K C.V ∧ C.delta ≠ 0 ∧
      (TensorProduct.map C.delta LinearMap.id).comp C.delta = 0) := by
  sorry

end OMA.S_mo_414144
