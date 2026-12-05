import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 303069: Injective dimension of A/AfA

Source: https://mathoverflow.net/questions/303069
Credit: @scipher888

Question: Let `A` be a finite-dimensional `K`-algebra of finite global dimension, and let
`AfA` be the trace in `A` of all finitely generated projective-injective left `A`-modules
(where `Af` is the direct sum of all indecomposable projective-injective left `A`-modules).
Is `injdim(A / AfA) = sup { injdim(S) - domdim(S) | S simple }`?
-/

namespace OMA.S_mo_303069

open CategoryTheory CategoryTheory.Abelian

/-- The left global dimension of a ring `A` in `ℕ∞`. -/
noncomputable def leftGlobalDim (A : Type) [Ring A] : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  ⨆ (M : ModuleCat.{0} A) (N : ModuleCat.{0} A) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)

/-- The injective dimension of a left `A`-module `M` in `ℕ∞`. -/
noncomputable def injDim (A : Type) [Ring A] (M : ModuleCat.{0} A) : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  ⨆ (X : ModuleCat.{0} A) (k : ℕ) (_ : Nontrivial (Ext.{0} X M k)), (k : ℕ∞)

/-- `M` has dominant dimension at least `d`: there exists an exact sequence
`0 → M → I_0 → I_1 → ... → I_{d-1}` where every `I_k` is finitely generated projective-injective. -/
def HasDomDimGe (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] (d : ℕ) : Prop :=
  ∃ (K : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (K i)) (_ : ∀ i, Module A (K i))
    (I : Fin d → Type) (_ : ∀ i, AddCommGroup (I i)) (_ : ∀ i, Module A (I i))
    (_ : ∀ i, Module.Finite A (I i)) (_ : ∀ i, Module.Projective A (I i))
    (_ : ∀ i, Module.Injective A (I i))
    (ι : ∀ i : Fin d, K i.castSucc →ₗ[A] I i)
    (π : ∀ i : Fin d, I i →ₗ[A] K i.succ),
    Nonempty (K 0 ≃ₗ[A] M) ∧
    ∀ i : Fin d, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

/-- The dominant dimension of a left `A`-module `M` in `ℕ∞`. -/
noncomputable def domDim (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : ℕ∞ :=
  ⨆ (d : ℕ) (_ : HasDomDimGe A M d), (d : ℕ∞)

/-- The two-sided ideal `AfA` viewed as a left `A`-submodule of `A`: the trace of all
finitely generated projective-injective left `A`-modules in `A`. -/
def traceProjInj (A : Type) [Ring A] : Submodule A A :=
  ⨆ (I : Type) (_ : AddCommGroup I) (_ : Module A I) (_ : Module.Finite A I)
    (_ : Module.Projective A I) (_ : Module.Injective A I) (φ : I →ₗ[A] A),
    LinearMap.range φ

set_option maxHeartbeats 400000 in
theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
      leftGlobalDim A < ⊤ →
      injDim A (ModuleCat.of A (A ⧸ traceProjInj A)) =
        ⨆ (S : Type) (_ : AddCommGroup S) (_ : Module A S) (_ : IsSimpleModule A S),
          injDim A (ModuleCat.of A S) - domDim A S := by
  sorry

end OMA.S_mo_303069
