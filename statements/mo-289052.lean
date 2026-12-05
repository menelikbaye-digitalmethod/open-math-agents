import Mathlib

/-!
# Artin algebras with all simple modules reflexive

Source: https://mathoverflow.net/questions/289052
Credit: @laurilehtinen

Question 2 of MathOverflow 289052 asks whether every Artin algebra `A` for which every
simple left `A`-module is reflexive must be self-injective.

Conventions:
* An Artin algebra is a ring `A` that is a finitely generated module over a commutative
  Artinian ring `R` via `[Algebra R A]`.
* For a left `A`-module `M`, its `A`-dual `M* = M →ₗ[A] A` carries the canonical right
  `A`-module (`Aᵐᵒᵖ`-module) structure `(op a • φ) m = φ m * a`, and the double dual
  `M** = (M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A` carries the canonical left `A`-module structure
  `(a • Ψ) φ = a * Ψ φ`.
* A module `M` is reflexive when the canonical evaluation map `M →ₗ[A] M**` is bijective.
* `main` states the affirmative answer to Question 2; a disproof exhibits an Artin algebra
  whose simple modules are all reflexive yet which is not self-injective.
-/

namespace OMA.S_mo_289052

/-- The canonical evaluation map `M → M**` from a left `A`-module to its `A`-double dual. -/
def evalMap (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] :
    M →ₗ[A] ((M →ₗ[A] A) →ₗ[MulOpposite A] A) where
  toFun m :=
    { toFun := fun φ => φ m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' m₁ m₂ := by
    ext φ
    exact map_add φ m₁ m₂
  map_smul' a m := by
    ext φ
    exact map_smul φ a m

/-- A left `A`-module is reflexive when the canonical evaluation map `M → M**` is bijective. -/
def IsReflexive (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Function.Bijective (evalMap A M)

theorem main :
    ∀ (R A : Type) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A],
      (∀ (M : Type) [AddCommGroup M] [Module A M], IsSimpleModule A M → IsReflexive A M) →
      Module.Injective A A := by
  sorry

end OMA.S_mo_289052
