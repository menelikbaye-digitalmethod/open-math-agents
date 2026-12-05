import Mathlib.Data.ENat.Lattice
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 315566: Partial tilting conjecture for algebras of finite global dimension

Source: https://mathoverflow.net/questions/315566
Credit: @scipher888

Question 1: Let `A` be a finite-dimensional `K`-algebra of finite global dimension, and let
`T` be a finitely generated partial tilting left `A`-module (`Ext_A^i(T, T) = 0` for all
`i ≥ 1`, and finite projective dimension). Is `T` a tilting module if and only if the number
of pairwise non-isomorphic indecomposable direct summands of `T` equals the number of
pairwise non-isomorphic simple left `A`-modules?
-/

namespace OMA.S_mo_315566

open CategoryTheory CategoryTheory.Abelian

/-- The left global dimension of a ring `A` in `ℕ∞`. -/
noncomputable def leftGlobalDim (A : Type) [Ring A] : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  ⨆ (M : ModuleCat.{0} A) (N : ModuleCat.{0} A) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)

/-- A module `M` is indecomposable if it is nontrivial and has no nontrivial direct sum
decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- `X` is a direct summand of `Y` as left `A`-modules. -/
def IsDirectSummand (A : Type) [Ring A]
    (X : Type) [AddCommGroup X] [Module A X]
    (Y : Type) [AddCommGroup Y] [Module A Y] : Prop :=
  ∃ (ι : X →ₗ[A] Y) (π : Y →ₗ[A] X), π.comp ι = LinearMap.id

/-- `X ∈ add(T)`: `X` is a direct summand of `T^m` for some `m : ℕ`. -/
def InAdd (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T]
    (X : Type) [AddCommGroup X] [Module A X] : Prop :=
  ∃ m : ℕ, IsDirectSummand A X (Fin m → T)

/-- `T` is a partial tilting module over an algebra of finite global dimension:
`Ext_A^i(T, T) = 0` for all `i ≥ 1`. -/
def IsPartialTilting (A : Type) [Ring A] (T : Type) [AddCommGroup T] [Module A T] : Prop :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  ∀ i : ℕ, 1 ≤ i → Subsingleton (Ext.{0} (ModuleCat.of A T) (ModuleCat.of A T) i)

/-- `A` admits a finite `add(T)`-coresolution `0 → A → T_0 → T_1 → ... → T_r → 0`. -/
def HasAddCoresolution (A : Type) [Ring A] (T : Type) [AddCommGroup T] [Module A T] : Prop :=
  ∃ (r : ℕ)
    (K : Fin (r + 1) → Type) (_ : ∀ i, AddCommGroup (K i)) (_ : ∀ i, Module A (K i))
    (U : Fin r → Type) (_ : ∀ i, AddCommGroup (U i)) (_ : ∀ i, Module A (U i))
    (ι : ∀ i : Fin r, K i.castSucc →ₗ[A] U i)
    (π : ∀ i : Fin r, U i →ₗ[A] K i.succ),
    Nonempty (K 0 ≃ₗ[A] A) ∧
    Subsingleton (K (Fin.last r)) ∧
    ∀ i : Fin r, InAdd A T (U i) ∧
      Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

/-- `T` has exactly `n` pairwise non-isomorphic indecomposable direct summands. -/
def HasNumIndecSummands (A : Type) [Ring A] (T : Type) [AddCommGroup T] [Module A T]
    (n : ℕ) : Prop :=
  ∃ (U : Fin n → Type) (_ : ∀ i, AddCommGroup (U i)) (_ : ∀ i, Module A (U i)),
    (∀ i, IsIndecomposable A (U i) ∧ IsDirectSummand A (U i) T) ∧
    (∀ i j, i ≠ j → IsEmpty (U i ≃ₗ[A] U j)) ∧
    ∀ (X : Type) [AddCommGroup X] [Module A X],
      IsIndecomposable A X → IsDirectSummand A X T → ∃ i, Nonempty (X ≃ₗ[A] U i)

/-- `A` has exactly `n` pairwise non-isomorphic simple left `A`-modules. -/
def HasNumSimpleModules (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ (S : Fin n → Type) (_ : ∀ i, AddCommGroup (S i)) (_ : ∀ i, Module A (S i)),
    (∀ i, IsSimpleModule A (S i)) ∧
    (∀ i j, i ≠ j → IsEmpty (S i ≃ₗ[A] S j)) ∧
    ∀ (X : Type) [AddCommGroup X] [Module A X],
      IsSimpleModule A X → ∃ i, Nonempty (X ≃ₗ[A] S i)

set_option maxHeartbeats 400000 in
theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
      leftGlobalDim A < ⊤ →
      ∀ (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T],
        IsPartialTilting A T →
        (HasAddCoresolution A T ↔
          ∃ n : ℕ, HasNumSimpleModules A n ∧ HasNumIndecSummands A T n) := by
  sorry

end OMA.S_mo_315566
