import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

/-!
# How "wild" can hereditarily decomposable continua be?

Source: https://mathoverflow.net/questions/502020

A subcontinuum is a nonempty compact connected subset. A decomposition of a
subcontinuum expresses it as the union of two proper subcontinua. Hereditary
decomposability requires such a decomposition for every nondegenerate
subcontinuum.

The question asks whether a hereditarily decomposable continuum can have a
nonempty open set contained in one member of every decomposition of the
whole space. We state the nonexistence assertion in the compact Hausdorff
setting, with the continuum itself nondegenerate so that it admits a
decomposition.
-/

namespace OMA.S_mo_502020

open Set

universe u

/-- A compact connected subset, with nonemptiness included in `IsConnected`. -/
def Subcontinuum {X : Type u} [TopologicalSpace X] (S : Set X) : Prop :=
  IsCompact S ∧ IsConnected S

/-- The two proper subcontinua in a decomposition of the subcontinuum `S`. -/
def Decomposition {X : Type u} [TopologicalSpace X] (S A B : Set X) : Prop :=
  Subcontinuum A ∧ Subcontinuum B ∧ A ⊂ S ∧ B ⊂ S ∧ A ∪ B = S

/-- Every nondegenerate subcontinuum has a decomposition. -/
def HereditarilyDecomposable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, Subcontinuum S → S.Nontrivial → ∃ A B, Decomposition S A B

/-- Every nonempty open set meets the exclusive parts of some decomposition. -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [Nontrivial X], HereditarilyDecomposable X →
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ A B, Decomposition univ A B ∧ ¬ U ⊆ A ∧ ¬ U ⊆ B := by
  sorry

end OMA.S_mo_502020
