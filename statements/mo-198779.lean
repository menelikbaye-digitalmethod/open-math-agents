import Mathlib

/-!
# Word metrics and orbit metrics of CAT(-1) actions

Source: https://mathoverflow.net/questions/198779

This states the first question for an arbitrary finite generating set.
A discrete action is read as a properly discontinuous action. The target
curvature bound is normalized to -1, with the distance scaling written
explicitly as in the source.
-/

namespace OMA.S_mo_198779

/-- Geodesicity and hyperbolic midpoint comparison characterize CAT(-1). -/
def IsCATNegOne (X : Type) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) ∧
  ∀ x y z m : X, dist x m = dist x y / 2 → dist m y = dist x y / 2 →
    2 * Real.cosh (dist x y / 2) * Real.cosh (dist z m) ≤
      Real.cosh (dist z x) + Real.cosh (dist z y)

def IsCocompactIsometric {G X : Type} [Group G] [MetricSpace X]
    [MulAction G X] : Prop :=
  (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) ∧
    CompactSpace (MulAction.orbitRel.Quotient G X)

noncomputable def wordDist {G : Type} [Group G] (S : Finset G) (g h : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G,
    w.length = n ∧ (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g⁻¹ * h}

theorem main :
    ∀ (G : Type) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      (∃ (Y : Type) (_ : MetricSpace Y) (_ : MulAction G Y),
        Nonempty Y ∧ IsCATNegOne Y ∧ IsCocompactIsometric (G := G) (X := Y) ∧
          ProperlyDiscontinuousSMul G Y) →
      ∃ (X : Type) (_ : MetricSpace X) (_ : MulAction G X) (x : X) (a C : ℝ),
        IsCATNegOne X ∧ IsCocompactIsometric (G := G) (X := X) ∧
          0 < a ∧ 0 < C ∧
          ∀ g h : G, |(wordDist S g h : ℝ) - a * dist (g • x) (h • x)| < C := by
  sorry

end OMA.S_mo_198779
