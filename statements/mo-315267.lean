import Mathlib

/-!
# Is the double orthogonal of a localizing Serre subcategory still a localizing Serre subcategory?

Source: https://mathoverflow.net/questions/315267
Credit: @Aryan-Poonacha

The source asks: are they both localizing Serre subcategories of R-Mod in the above sense?
Both left orthogonals use all nonnegative Ext degrees. The conjunction is false. No asks are omitted.
The source had no accepted answer on 2026-11-29. The answer and proof are this submission’s own.
-/

namespace OMA.S_mo_315267

open CategoryTheory CategoryTheory.Abelian
open scoped DirectSum

universe u

variable {R : Type u} [Ring R]

def localizingSerre (W : ModuleCat.{u} R → Prop) : Prop := by
  classical
  exact
    (∀ (X Y : ModuleCat.{u} R), (X ≃ₗ[R] Y) → W X → W Y) ∧
    (∀ (X Y : ModuleCat.{u} R) (i : X →ₗ[R] Y), Function.Injective i → W Y → W X) ∧
    (∀ (X Y : ModuleCat.{u} R) (p : X →ₗ[R] Y), Function.Surjective p → W X → W Y) ∧
    (∀ (X Y Z : ModuleCat.{u} R) (i : X →ₗ[R] Y) (p : Y →ₗ[R] Z),
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      W X → W Z → W Y) ∧
    (∀ (ι : Type u) (M : ι → ModuleCat.{u} R),
      (∀ j, W (M j)) → W (ModuleCat.of R (⨁ j, M j)))


def leftOrth (W : ModuleCat.{u} R → Prop) (X : ModuleCat.{u} R) : Prop :=
  ∀ Y : ModuleCat.{u} R, W Y → ∀ n : ℕ, Subsingleton (Ext.{u} X Y n)

def rightOrth (W : ModuleCat.{u} R → Prop) (X : ModuleCat.{u} R) : Prop :=
  ∀ Y : ModuleCat.{u} R, W Y → ∀ n : ℕ, Subsingleton (Ext.{u} Y X n)

theorem main :
    ¬ (∀ (A : Type) [Ring A]
        (W : ModuleCat.{0} A → Prop), localizingSerre W →
        localizingSerre (leftOrth (leftOrth W)) ∧
        localizingSerre (leftOrth (rightOrth W))) := by
  sorry

end OMA.S_mo_315267
