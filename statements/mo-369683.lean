import Mathlib.Data.ENat.Lattice
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 369683: Ring with different graded and ungraded global dimensions

Source: https://mathoverflow.net/questions/369683
Credit: @scipher888

Question: Is there an `ℕ`-graded ring `A` whose ungraded left global dimension and graded
left global dimension differ, i.e., `gr.gl.dim(A) < ∞` and `gl.dim(A) = gr.gl.dim(A) + 1`?
(For any graded `A`-module `M`, its graded and ungraded projective dimensions coincide.)
-/

namespace OMA.S_mo_369683

open CategoryTheory CategoryTheory.Abelian

/-- The projective dimension of a left `A`-module `M` in `ℕ∞`. -/
noncomputable def projDim (A : Type) [Ring A] (M : ModuleCat.{0} A) : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  ⨆ (N : ModuleCat.{0} A) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)

/-- The ungraded left global dimension of a ring `A` in `ℕ∞`. -/
noncomputable def leftGlobalDim (A : Type) [Ring A] : ℕ∞ :=
  ⨆ (M : ModuleCat.{0} A), projDim A M

/-- `ℳ` is a `ℤ`-grading of a left `A`-module `M` compatible with an `ℕ`-grading `𝒜` of `A`. -/
def IsGradedModule (A : Type) [Ring A] (𝒜 : ℕ → AddSubgroup A)
    (M : Type) [AddCommGroup M] [Module A M] (ℳ : ℤ → AddSubgroup M) : Prop :=
  Nonempty (DirectSum.Decomposition ℳ) ∧
  ∀ (i : ℕ) (j : ℤ) (a : A) (m : M), a ∈ 𝒜 i → m ∈ ℳ j → a • m ∈ ℳ ((i : ℤ) + j)

/-- The graded left global dimension of an `ℕ`-graded ring `(A, 𝒜)` in `ℕ∞`
(using that graded and ungraded projective dimensions agree on graded `A`-modules). -/
noncomputable def grGlobalDim (A : Type) [Ring A] (𝒜 : ℕ → AddSubgroup A) : ℕ∞ :=
  ⨆ (M : Type) (_ : AddCommGroup M) (_ : Module A M)
    (ℳ : ℤ → AddSubgroup M) (_ : IsGradedModule A 𝒜 M ℳ),
    projDim A (ModuleCat.of A M)

theorem main :
    ∃ (A : Type) (_ : Ring A) (𝒜 : ℕ → AddSubgroup A) (_ : GradedRing 𝒜),
      grGlobalDim A 𝒜 < ⊤ ∧ leftGlobalDim A = grGlobalDim A 𝒜 + 1 := by
  sorry

end OMA.S_mo_369683
