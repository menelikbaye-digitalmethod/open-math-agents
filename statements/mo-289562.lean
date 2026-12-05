import Mathlib.Data.ENat.Lattice
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 289562: Global dimension of Noetherian rings

Source: https://mathoverflow.net/questions/289562
Credit: @scipher888

Open problems from Goodearl and Warfield (2004), An Introduction to Noncommutative
Noetherian Rings:
1. Is the (Gabriel-Rentschler) Krull dimension less than or equal to the global dimension
   of every (left and right) Noetherian ring `R`?
2. Is the left global dimension of every (left and right) Noetherian ring `R` equal to
   the supremum of the projective dimensions of the simple left `R`-modules?
-/

namespace OMA.S_mo_289562

open CategoryTheory CategoryTheory.Abelian

/-- The projective dimension of a left `R`-module `M` in `ℕ∞`. -/
noncomputable def projDim (R : Type) [Ring R] (M : ModuleCat.{0} R) : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)

/-- The left global dimension of a ring `R` in `ℕ∞`. -/
noncomputable def leftGlobalDim (R : Type) [Ring R] : ℕ∞ :=
  ⨆ (M : ModuleCat.{0} R), projDim R M

/-- `HasKrullDevLe n S` holds when the subset `S` of a poset `L` has Gabriel-Rentschler
Krull deviation at most `n : ℕ`. -/
def HasKrullDevLe {L : Type} [PartialOrder L] : ℕ → Set L → Prop
  | 0, S =>
      ∀ a : ℕ → L, (∀ i, a i ∈ S) → (∀ i, a (i + 1) ≤ a i) →
        ∃ N, ∀ i, N ≤ i → a (i + 1) = a i
  | n + 1, S =>
      ∀ a : ℕ → L, (∀ i, a i ∈ S) → (∀ i, a (i + 1) ≤ a i) →
        ∃ N, ∀ i, N ≤ i → HasKrullDevLe n {x ∈ S | a (i + 1) ≤ x ∧ x ≤ a i}

theorem main :
    (∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
      leftGlobalDim R ≤ (n : ℕ∞) →
      HasKrullDevLe n (Set.univ : Set (Submodule R R))) ∧
    (∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
      leftGlobalDim R =
        ⨆ (S : Type) (_ : AddCommGroup S) (_ : Module R S) (_ : IsSimpleModule R S),
          projDim R (ModuleCat.of R S)) := by
  sorry

end OMA.S_mo_289562
