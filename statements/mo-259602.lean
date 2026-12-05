import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 259602: Finitistic dimension equal to the dominant dimension

Source: https://mathoverflow.net/questions/259602
Credit: @scipher888

Question: Given a finite-dimensional self-injective `K`-algebra `A` and a finitely generated
indecomposable non-projective `A`-module `N`, let `M := A ⊕ N` and `B := End_A(M)`.
Does `B` always have dominant dimension equal to its finitistic dimension?
Here `domdim(B) = inf { i ≥ 1 | Ext_A^i(M, M) ≠ 0 } + 1` (in `ℕ∞`), and `findim(B)` is
the supremum of finite projective dimensions of finitely generated left `B`-modules.
-/

namespace OMA.S_mo_259602

open CategoryTheory CategoryTheory.Abelian

/-- A module `M` is indecomposable if it is nontrivial and has no nontrivial direct sum
decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- The projective dimension of a left `B`-module `X` in `ℕ∞`: the supremum of all `k : ℕ`
such that `Ext_B^k(X, Y) ≠ 0` for some left `B`-module `Y`. -/
noncomputable def projDim (B : Type) [Ring B] (X : ModuleCat.{0} B) : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  ⨆ (Y : ModuleCat.{0} B) (k : ℕ) (_ : Nontrivial (Ext.{0} X Y k)), (k : ℕ∞)

/-- The (little) finitistic dimension of a ring `B` in `ℕ∞`: the supremum of projective
dimensions of finitely generated left `B`-modules of finite projective dimension. -/
noncomputable def finitisticDim (B : Type) [Ring B] : ℕ∞ :=
  ⨆ (X : Type) (_ : AddCommGroup X) (_ : Module B X) (_ : Module.Finite B X)
    (_ : projDim B (ModuleCat.of B X) < ⊤), projDim B (ModuleCat.of B X)

/-- The dominant dimension of `End_A(M)` for a generator-cogenerator `M = A ⊕ N` over a
self-injective algebra `A`, given by `inf { i ≥ 1 | Ext_A^i(M, M) ≠ 0 } + 1` in `ℕ∞`. -/
noncomputable def domDimEnd (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  sInf {i : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ i = (k : ℕ∞) ∧
    Nontrivial (Ext.{0} (ModuleCat.of A M) (ModuleCat.of A M) k)} + 1

set_option maxHeartbeats 400000 in
theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
      [Module.Injective A A]
      (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
      IsIndecomposable A N →
      ¬ Module.Projective A N →
      domDimEnd A (A × N) = finitisticDim (Module.End A (A × N)) := by
  sorry

end OMA.S_mo_259602
