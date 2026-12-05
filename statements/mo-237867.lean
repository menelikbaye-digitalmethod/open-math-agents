import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Rank-one isometries of CAT(0) groups without a copy of ℤ²

Source: https://mathoverflow.net/questions/237867
The action is on a nonempty proper CAT(0) metric space, as in the
usual definition of a CAT(0) group acting geometrically.
-/
namespace OMA.S_mo_237867

/-- Midpoint (CN) characterization of CAT(0) for complete metric spaces.
Completeness is supplied by properness in the main statement. -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X,
    dist x m = dist x y / 2 ∧ dist y m = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- An isometric, proper and cocompact action of a discrete group. -/
def Geometric (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  (∀ g : G, Isometry (fun x : X => g • x)) ∧
  (∀ K : Set X, IsCompact K → Set.Finite {g : G | ∃ x ∈ K, g • x ∈ K}) ∧
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ (g : G) (y : X), y ∈ K ∧ g • y = x

def IsAxis {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (g : G) (a : ℝ → X) : Prop :=
  Isometry a ∧ ∃ L : ℝ, 0 < L ∧ ∀ t, g • a t = a (t + L)

/-- Extends the parametrization of an axis by an isometric Euclidean half-plane.
The distance equation is written in squared form. -/
def BoundsFlatHalfPlane {X : Type*} [MetricSpace X] (a : ℝ → X) : Prop :=
  ∃ F : ℝ → {s : ℝ // 0 ≤ s} → X,
    (∀ t, F t ⟨0, le_rfl⟩ = a t) ∧
    ∀ t u (s v : {s : ℝ // 0 ≤ s}),
      dist (F t s) (F u v) ^ 2 = (t - u) ^ 2 + ((s : ℝ) - (v : ℝ)) ^ 2

def RankOne {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
    (g : G) : Prop :=
  (∃ a : ℝ → X, IsAxis g a) ∧
  ∀ a : ℝ → X, IsAxis g a → ¬ BoundsFlatHalfPlane a

theorem main :
∀ (G X : Type*) [Group G] [IsMulTorsionFree G]
    [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X]
    (_hCAT : CATZero X) (_hgeom : Geometric G X)
    (_hNotVC : ¬ ∃ g : G, (Subgroup.zpowers g).index ≠ 0)
    (_hNoZ2 : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f),
    ∃ g : G, RankOne (X := X) g := by

  sorry

end OMA.S_mo_237867
