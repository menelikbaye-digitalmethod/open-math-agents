import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 361876: On grades of torsion modules in Noetherian rings

Source: https://mathoverflow.net/questions/361876
Credit: @scipher888

Question: Let `A` be a (not necessarily commutative) two-sided Noetherian ring and `n ≥ 2`.
Does `A` have dominant dimension at least `n` (meaning `A` admits an exact sequence
`0 → A → I_0 → ... → I_{n-1}` with each `I_k` injective and flat) if and only if
`gr(t(M)) ≥ n` for every finitely generated left `A`-module `M`, where `t(M) = ker(M → M**)`
is the torsion submodule of `M` and `gr(N) = inf { i ≥ 0 | Ext_A^i(N, A) ≠ 0 }`?
-/

namespace OMA.S_mo_361876

open CategoryTheory CategoryTheory.Abelian

/-- Equational criterion for flatness of a left `A`-module `I` over an arbitrary ring `A`. -/
def IsFlatLeftModule (A : Type) [Ring A] (I : Type) [AddCommGroup I] [Module A I] : Prop :=
  ∀ (k : ℕ) (a : Fin k → A) (x : Fin k → I),
    (∑ j : Fin k, a j • x j) = 0 →
    ∃ (m : ℕ) (b : Fin k → Fin m → A) (y : Fin m → I),
      (∀ j : Fin k, x j = ∑ l : Fin m, b j l • y l) ∧
      (∀ l : Fin m, (∑ j : Fin k, a j * b j l) = 0)

/-- `A` has dominant dimension at least `n` (for Noetherian rings: `A` embeds into an exact
sequence `0 → A → I_0 → I_1 → ... → I_{n-1}` with every `I_k` injective and flat). -/
def HasFlatInjDomDimGe (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ (K : Fin (n + 1) → Type) (_ : ∀ i, AddCommGroup (K i)) (_ : ∀ i, Module A (K i))
    (I : Fin n → Type) (_ : ∀ i, AddCommGroup (I i)) (_ : ∀ i, Module A (I i))
    (_ : ∀ i, Module.Injective A (I i)) (_ : ∀ i, IsFlatLeftModule A (I i))
    (ι : ∀ i : Fin n, K i.castSucc →ₗ[A] I i)
    (π : ∀ i : Fin n, I i →ₗ[A] K i.succ),
    Nonempty (K 0 ≃ₗ[A] A) ∧
    ∀ i : Fin n, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

/-- The torsion submodule `t(M) = ker(ev_M : M → M**)` of a left `A`-module `M`,
consisting of all `m ∈ M` annihilated by every `A`-linear map `M →ₗ[A] A`. -/
def torsionSubmodule (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] :
    Submodule A M :=
  ⨅ f : M →ₗ[A] A, LinearMap.ker f

/-- The grade of a left `A`-module `N` in `ℕ∞`: `inf { i ≥ 0 | Ext_A^i(N, A) ≠ 0 }`. -/
noncomputable def grade (A : Type) [Ring A] (N : Type) [AddCommGroup N] [Module A N] : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  sInf {i : ℕ∞ | ∃ k : ℕ, i = (k : ℕ∞) ∧
    Nontrivial (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A A) k)}

theorem main :
    ∀ (A : Type) [Ring A] [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ] (n : ℕ),
      2 ≤ n →
      (HasFlatInjDomDimGe A n ↔
        ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
          (n : ℕ∞) ≤ grade A (torsionSubmodule A M)) := by
  sorry

end OMA.S_mo_361876
