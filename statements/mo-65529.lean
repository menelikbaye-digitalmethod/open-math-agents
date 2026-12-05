import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Sheaves.Presheaf

/-!
# MathOverflow 65529

Two definitions of Cech cohomology: for a topological space `X`, an open cover `U : I → Opens X`
indexed by a linearly ordered type `I`, and a presheaf `F` of abelian groups on `X`, the
canonical restriction homomorphism from the cohomology of the full Cech complex (all
`(n + 1)`-tuples) to the cohomology of the ordered Cech complex (strictly increasing
`(n + 1)`-tuples) is an isomorphism in every degree `n : ℕ`.
-/

namespace OMA.S_mo_65529

open CategoryTheory TopologicalSpace Opposite

abbrev CechFull (X I : Type) [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    (n : ℕ) : Type :=
  ∀ σ : Fin (n + 1) → I, ToType (F.obj (op (⨅ k, U (σ k))))

abbrev CechOrd (X I : Type) [TopologicalSpace X] [LinearOrder I]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    (n : ℕ) : Type :=
  ∀ σ : Fin (n + 1) ↪o I, ToType (F.obj (op (⨅ k, U (σ k))))

def dFull (X I : Type) [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    (n : ℕ) : CechFull X I U F n →+ CechFull X I U F (n + 1) where
  toFun α := fun σ =>
    ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      F.map (homOfLE (le_iInf fun j => iInf_le (fun m => U (σ m)) (k.succAbove j))).op
        (α (σ ∘ k.succAbove))
  map_zero' := by
    funext σ
    simp only [Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
  map_add' α β := by
    funext σ
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

def dOrd (X I : Type) [TopologicalSpace X] [LinearOrder I]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    (n : ℕ) : CechOrd X I U F n →+ CechOrd X I U F (n + 1) where
  toFun β := fun σ =>
    ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      F.map (homOfLE (le_iInf fun j => iInf_le (fun m => U (σ m)) (k.succAbove j)) :
        (⨅ m, U (σ m)) ⟶ (⨅ j, U (((Fin.succAboveOrderEmb k).trans σ) j))).op
        (β ((Fin.succAboveOrderEmb k).trans σ))
  map_zero' := by
    funext σ
    simp only [Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
  map_add' α β := by
    funext σ
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

def cechRestrict (X I : Type) [TopologicalSpace X] [LinearOrder I]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    (n : ℕ) : CechFull X I U F n →+ CechOrd X I U F n where
  toFun α σ := α σ
  map_zero' := rfl
  map_add' _ _ := rfl

def cohomSub {C : ℕ → Type} [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (n : ℕ) : AddSubgroup (AddMonoidHom.ker (d n)) :=
  match n with
  | 0 => ⊥
  | m + 1 => (AddMonoidHom.range (d m)).comap (AddMonoidHom.ker (d (m + 1))).subtype

def cohom {C : ℕ → Type} [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (n : ℕ) : Type :=
  AddMonoidHom.ker (d n) ⧸ cohomSub d n

instance instAddCommGroupCohom {C : ℕ → Type} [∀ n, AddCommGroup (C n)]
    (d : ∀ n, C n →+ C (n + 1)) (n : ℕ) : AddCommGroup (cohom d n) :=
  QuotientAddGroup.Quotient.addCommGroup _

def cechRestrictCocycle (X I : Type) [TopologicalSpace X] [LinearOrder I]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    (n : ℕ) :
    AddMonoidHom.ker (dFull X I U F n) →+ AddMonoidHom.ker (dOrd X I U F n) where
  toFun α := ⟨cechRestrict X I U F n α.1, by
    rw [AddMonoidHom.mem_ker]
    funext σ
    have hα := AddMonoidHom.mem_ker.mp α.2
    exact congrArg (fun f => f σ) hα⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

def cechRestrictCohom (X I : Type) [TopologicalSpace X] [LinearOrder I]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    (n : ℕ) :
    cohom (dFull X I U F) n →+ cohom (dOrd X I U F) n :=
  QuotientAddGroup.map (cohomSub (dFull X I U F) n) (cohomSub (dOrd X I U F) n)
    (cechRestrictCocycle X I U F n) (by
      cases n with
      | zero => exact bot_le
      | succ m =>
        rintro ⟨α, hα⟩ ⟨β, hβ⟩
        refine ⟨cechRestrict X I U F m β, ?_⟩
        funext σ
        exact congrArg (fun f => f σ) hβ)

theorem main :
    ∀ (X I : Type) [TopologicalSpace X] [LinearOrder I]
      (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
      (n : ℕ),
      Function.Bijective (cechRestrictCohom X I U F n) := by
  sorry

end OMA.S_mo_65529
