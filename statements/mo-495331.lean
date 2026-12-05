import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# MathOverflow 495331: Von Neumann regular ring with arbitrary left and right global dimensions

Source: https://mathoverflow.net/questions/495331
Credit: @scipher888

Question: Given arbitrary `1 ≤ n ≤ m ≤ ∞`, does there exist a von Neumann regular ring `R`
with right global dimension `r.gldim(R) = n` and left global dimension `l.gldim(R) = m`?
-/

namespace OMA.S_mo_495331

open CategoryTheory CategoryTheory.Abelian

/-- A ring `R` is von Neumann regular if for every `a ∈ R` there exists `x ∈ R` with
`a * x * a = a`. -/
def IsVonNeumannRegular (R : Type) [Ring R] : Prop :=
  ∀ a : R, ∃ x : R, a * x * a = a

/-- The left global dimension of a ring `R` in `ℕ∞`: the supremum of all `k : ℕ` for which
there exist left `R`-modules `M, N` with `Ext_R^k(M, N) ≠ 0`. -/
noncomputable def leftGlobalDim (R : Type) [Ring R] : ℕ∞ :=
  letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  ⨆ (M : ModuleCat.{0} R) (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)

/-- The right global dimension of a ring `R` in `ℕ∞`, defined as the left global dimension
of the opposite ring `Rᵐᵒᵖ`. -/
noncomputable def rightGlobalDim (R : Type) [Ring R] : ℕ∞ :=
  leftGlobalDim Rᵐᵒᵖ

theorem main :
    ∀ n m : ℕ∞, 1 ≤ n → n ≤ m →
      ∃ (R : Type) (_ : Ring R),
        IsVonNeumannRegular R ∧ rightGlobalDim R = n ∧ leftGlobalDim R = m := by
  sorry

end OMA.S_mo_495331
