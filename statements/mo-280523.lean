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
# MathOverflow 280523: Bounds on global and dominant dimension of representation-finite algebras

Source: https://mathoverflow.net/questions/280523
Credit: @scipher888

Conjecture: For a field `K` and `n ≥ 1`, let `X_n` be the class of representation-finite
finite-dimensional `K`-algebras with `n` pairwise non-isomorphic simple left modules. Then:
- `sup { gldim(A) | A ∈ X_n, gldim(A) < ∞ } = 2n - 2`, and
- `sup { domdim(A) | A ∈ X_n, domdim(A) < ∞ } = 2n - 2`.
-/

namespace OMA.S_mo_280523

open CategoryTheory CategoryTheory.Abelian

/-- The left global dimension of a ring `A` in `ℕ∞`. -/
noncomputable def leftGlobalDim (A : Type) [Ring A] : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  ⨆ (M : ModuleCat.{0} A) (N : ModuleCat.{0} A) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)

/-- `A` has dominant dimension at least `d`: there exists an exact sequence
`0 → A → I_0 → I_1 → ... → I_{d-1}` where every `I_k` is finitely generated projective-injective. -/
def HasDomDimGe (A : Type) [Ring A] (d : ℕ) : Prop :=
  ∃ (K : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (K i)) (_ : ∀ i, Module A (K i))
    (I : Fin d → Type) (_ : ∀ i, AddCommGroup (I i)) (_ : ∀ i, Module A (I i))
    (_ : ∀ i, Module.Finite A (I i)) (_ : ∀ i, Module.Projective A (I i))
    (_ : ∀ i, Module.Injective A (I i))
    (ι : ∀ i : Fin d, K i.castSucc →ₗ[A] I i)
    (π : ∀ i : Fin d, I i →ₗ[A] K i.succ),
    Nonempty (K 0 ≃ₗ[A] A) ∧
    ∀ i : Fin d, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

/-- The dominant dimension of a ring `A` in `ℕ∞`. -/
noncomputable def domDim (A : Type) [Ring A] : ℕ∞ :=
  ⨆ (d : ℕ) (_ : HasDomDimGe A d), (d : ℕ∞)

/-- A module `M` is indecomposable if it is nontrivial and has no nontrivial direct sum
decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- `A` is representation-finite: there are only finitely many isomorphism classes of
finitely generated indecomposable left `A`-modules. -/
def IsRepFinite (A : Type) [Ring A] : Prop :=
  ∃ (m : ℕ) (U : Fin m → Type) (_ : ∀ i, AddCommGroup (U i)) (_ : ∀ i, Module A (U i)),
    ∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
      IsIndecomposable A X → ∃ i, Nonempty (X ≃ₗ[A] U i)

/-- `A` has exactly `n` pairwise non-isomorphic simple left `A`-modules. -/
def HasNumSimpleModules (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ (S : Fin n → Type) (_ : ∀ i, AddCommGroup (S i)) (_ : ∀ i, Module A (S i)),
    (∀ i, IsSimpleModule A (S i)) ∧
    (∀ i j, i ≠ j → IsEmpty (S i ≃ₗ[A] S j)) ∧
    ∀ (X : Type) [AddCommGroup X] [Module A X],
      IsSimpleModule A X → ∃ i, Nonempty (X ≃ₗ[A] S i)

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      (⨆ (A : Type) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A)
        (_ : IsRepFinite A) (_ : HasNumSimpleModules A n) (_ : leftGlobalDim A < ⊤),
        leftGlobalDim A) = ((2 * n - 2 : ℕ) : ℕ∞) ∧
      (⨆ (A : Type) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A)
        (_ : IsRepFinite A) (_ : HasNumSimpleModules A n) (_ : domDim A < ⊤),
        domDim A) = ((2 * n - 2 : ℕ) : ℕ∞) := by
  sorry

end OMA.S_mo_280523
