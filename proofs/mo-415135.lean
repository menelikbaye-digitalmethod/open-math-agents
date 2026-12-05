import OMAStatements.S_mo_415135
import Mathlib
open CategoryTheory Simplicial Opposite OMA.S_mo_415135
namespace OMA.S_mo_415135
private def classify {X : SSet.{0}} {G : Type} [AddCommGroup G] {n : ℕ} (c : Z X G n) : X ⟶ K G n where
  app a := ↾(fun x => pull (yonedaEquiv.symm x) c)
  naturality := by
    intro a b f
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext t
    change c.val (X.map t.op (X.map f x)) = c.val (X.map (t ≫ f.unop).op x)
    simp [FunctorToTypes.map_comp_apply]

private def univC (G : Type) [AddCommGroup G] (n : ℕ) : Z (K G n) G n :=
  ⟨fun c => c.val (𝟙 _), by
    constructor
    · intro k hk f c
      change c.val (𝟙 _ ≫ f) = 0
      have h := c.property.1 k hk f (𝟙 _)
      change c.val (f ≫ 𝟙 _) = 0 at h
      simpa using h
    · intro c
      change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • c.val (𝟙 _ ≫ SimplexCategory.δ i)) = 0
      have h := c.property.2 (𝟙 _)
      change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • c.val (SimplexCategory.δ i ≫ 𝟙 _)) = 0 at h
      simpa using h⟩

private def clsEquiv (X : SSet.{0}) (G : Type) [AddCommGroup G] (n : ℕ) : Z X G n ≃ (X ⟶ K G n) where
  toFun := classify
  invFun f := pull f (univC G n)
  left_inv c := by
    apply Subtype.ext
    funext x
    change c.val (X.map (𝟙 _) x) = c.val x
    simp
  right_inv f := by
    apply NatTrans.ext
    funext a
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext t
    change (f.app _ (X.map t.op x)).val (𝟙 _) = (f.app _ x).val t
    rw [f.naturality_apply t.op]
    change (f.app _ x).val (𝟙 _ ≫ t) = _
    simp
end OMA.S_mo_415135

theorem OMA.solution : type_of% @OMA.S_mo_415135.main := by
  intro G _ n
  refine ⟨fun X => clsEquiv X G n, ?_, ?_⟩
  · intros; rfl
  · intro B _ j T nat
    obtain ⟨u, hu⟩ := Quot.exists_rep (T (K G n) (Quot.mk _ (univC G n)))
    refine ⟨u, fun X c => ?_⟩
    have h := nat X _ (classify c) (univC G n) u hu.symm
    have e : pull (classify c) (univC G n) = c := (clsEquiv X G n).left_inv c
    rwa [e] at h
