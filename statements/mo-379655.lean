import Mathlib

/-!
# Dualizable objects with respect to the substitution product

MathOverflow #379655 considers the functor category `[Fin, Set]` equipped with the substitution
monoidal product `F ◇ G := (Lan_J F) ∘ G`, where `J : Fin → Set` is the inclusion of finite sets
into all sets (`FintypeCat.incl`). Under the monoidal equivalence `Lan_J : ([Fin, Set], ◇) ≃
(End_fin(Set), ∘)`, a right dual (resp. left dual) of `F` in `([Fin, Set], ◇)` corresponds to an
adjunction `Lan_J F ⊣ Lan_J G` (resp. `Lan_J G ⊣ Lan_J F`) between left Kan extensions along `J`.

The question asks to characterize the dualizable objects and asks whether dualizability of `F` is
equivalent to `Lan_J F : Set → Set` preserving all small colimits (so `F ≅ E × -` with dual
`n ↦ (E → n)` for `E = F 1`).

We formalize the complete answer:
1. `F` has a right dual with respect to `◇` if and only if `F ≅ J ⋙ (E × -)` for some finite
   type `E` (in which case its right dual is `J ⋙ (E → -)`).
2. `F` has a left dual with respect to `◇` if and only if `F ≅ J ⋙ (E → -)` for some finite
   type `E` (in which case its left dual is `J ⋙ (E × -)`).
3. Refutation of the conjectured equivalence: for `F₀ := J ⋙ (ℕ × -)`, `ℕ × -` is the left Kan
   extension `Lan_J F₀` and preserves all small colimits, yet `F₀` has neither a right dual nor a
   left dual with respect to `◇` because `ℕ` is infinite.

Source: https://mathoverflow.net/questions/379655
-/

namespace OMA.S_mo_379655

open CategoryTheory CategoryTheory.Limits

def prodFunctor (E : Type) : Type ⥤ Type where
  obj X := E × X
  map f := TypeCat.ofHom fun p => (p.1, f p.2)

def expFunctor (E : Type) : Type ⥤ Type where
  obj X := E → X
  map f := TypeCat.ofHom fun g => f ∘ g

def HasRightDual (F : FintypeCat.{0} ⥤ Type) : Prop :=
  ∃ (G : FintypeCat.{0} ⥤ Type) (Fhat Ghat : Type ⥤ Type)
    (αF : F ⟶ FintypeCat.incl.{0} ⋙ Fhat)
    (αG : G ⟶ FintypeCat.incl.{0} ⋙ Ghat),
    Fhat.IsLeftKanExtension αF ∧
    Ghat.IsLeftKanExtension αG ∧
    Nonempty (Fhat ⊣ Ghat)

def HasLeftDual (F : FintypeCat.{0} ⥤ Type) : Prop :=
  ∃ (G : FintypeCat.{0} ⥤ Type) (Fhat Ghat : Type ⥤ Type)
    (αF : F ⟶ FintypeCat.incl.{0} ⋙ Fhat)
    (αG : G ⟶ FintypeCat.incl.{0} ⋙ Ghat),
    Fhat.IsLeftKanExtension αF ∧
    Ghat.IsLeftKanExtension αG ∧
    Nonempty (Ghat ⊣ Fhat)

theorem main :
    (∀ F : FintypeCat.{0} ⥤ Type,
      HasRightDual F ↔
        ∃ (E : Type) (_ : Finite E),
          Nonempty (F ≅ FintypeCat.incl.{0} ⋙ prodFunctor E)) ∧
    (∀ F : FintypeCat.{0} ⥤ Type,
      HasLeftDual F ↔
        ∃ (E : Type) (_ : Finite E),
          Nonempty (F ≅ FintypeCat.incl.{0} ⋙ expFunctor E)) ∧
    ((prodFunctor ℕ).IsLeftKanExtension (Iso.refl (FintypeCat.incl.{0} ⋙ prodFunctor ℕ)).hom ∧
      PreservesColimits (prodFunctor ℕ) ∧
      ¬ HasRightDual (FintypeCat.incl.{0} ⋙ prodFunctor ℕ) ∧
      ¬ HasLeftDual (FintypeCat.incl.{0} ⋙ prodFunctor ℕ)) := by
  sorry

end OMA.S_mo_379655
