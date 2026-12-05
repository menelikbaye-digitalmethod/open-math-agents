import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Set.Countable

/-!
# Decomposition of simply connected planar domains by crosscuts

Left to Solve: https://lefttosolve.com/p/mo-510489
Source: https://mathoverflow.net/questions/510489
-/

open Set
open scoped BigOperators

namespace OMA.S_mo_510489

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Curve := ℝ → Plane

def interval : Set ℝ := Icc 0 1

def IsPath (U : Set Plane) (x y : Plane) (γ : Curve) : Prop :=
  ContinuousOn γ interval ∧ MapsTo γ interval U ∧ γ 0 = x ∧ γ 1 = y

/-- Path-connected and every loop can be contracted through based loops. -/
def IsSimplyConnected (U : Set Plane) : Prop :=
  U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, ∃ γ : Curve, IsPath U x y γ) ∧
  ∀ x ∈ U, ∀ γ : Curve, IsPath U x x γ →
    ∃ H : ℝ × ℝ → Plane,
      ContinuousOn H (interval ×ˢ interval) ∧
      MapsTo H (interval ×ˢ interval) U ∧
      (∀ s ∈ interval, H (0,s) = γ s ∧ H (1,s) = x) ∧
      (∀ t ∈ interval, H (t,0) = x ∧ H (t,1) = x)

/-- The two endpoints are on the original domain boundary.
The rest of a crosscut lies in the domain. -/
def IsCrosscut (U : Set Plane) (γ : Curve) : Prop :=
  ContinuousOn γ interval ∧ InjOn γ interval ∧
  γ 0 ∈ frontier U ∧ γ 1 ∈ frontier U ∧ MapsTo γ (Ioo 0 1) U

def remainder (U : Set Plane) (C : Set Curve) : Set Plane :=
  U \ ⋃ γ ∈ C, γ '' Ioo 0 1

/-- Upper bound on rectifiable length, via every polygonal partition. -/
def LengthLE (γ : Curve) (ℓ : ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin (n+1) → ℝ),
    StrictMono t → t 0 = 0 → t (Fin.last n) = 1 →
      (∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ))) ≤ ℓ

/-- Every path component is C-quasiconvex. Quantifying over positive
length slack encodes the infimum over paths without assuming attainment. -/
def ComponentsQuasiconvex (V : Set Plane) (C : ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, (∃ γ : Curve, IsPath V x y γ) →
    ∀ ε > 0, ∃ γ : Curve, IsPath V x y γ ∧ LengthLE γ (C * dist x y + ε)

def CrosscutDecomposition : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ U : Set Plane, IsOpen U → IsSimplyConnected U →
      ∃ cuts : Set Curve,
        cuts.Countable ∧
        (∀ γ ∈ cuts, IsCrosscut U γ) ∧
        (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η →
          Disjoint (γ '' Ioo 0 1) (η '' Ioo 0 1)) ∧
        IsOpen (remainder U cuts) ∧
        ComponentsQuasiconvex (remainder U cuts) C

/-- Statement only; no proof is claimed. -/
theorem main : CrosscutDecomposition := by
  sorry

end OMA.S_mo_510489

