import Mathlib

/-!
# MathOverflow 365576: A zero-width axis in a rank-one CAT(0) space

https://mathoverflow.net/questions/365576 asks whether a proper geodesically
complete CAT(0) space with a rank-one line and a geometric group action
necessarily has a zero-width line that is an axis of a group element.
-/

namespace OMA.S_mo_365576

def catZero (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X,
    dist x m = dist x y / 2 ∧ dist y m = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

def geodesicallyComplete (X : Type) [MetricSpace X] : Prop :=
  ∀ a b : ℝ, a < b → ∀ f : ℝ → X,
    (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (f s) (f t) = dist s t) →
    ∃ γ : ℝ → X, Isometry γ ∧ Set.EqOn γ f (Set.Icc a b)

def boundsFlat {X : Type} [MetricSpace X] (γ : ℝ → X) (heights : Set ℝ) : Prop :=
  ∃ f : ℝ → ℝ → X,
    (∀ t : ℝ, f t 0 = γ t) ∧
    ∀ (s t : ℝ), ∀ h ∈ heights, ∀ k ∈ heights,
      dist (f s h) (f t k) ^ 2 = (s - t) ^ 2 + (h - k) ^ 2

theorem main :
    ∀ (X G : Type) [MetricSpace X] [ProperSpace X] [Group G] [MulAction G X],
      catZero X → geodesicallyComplete X →
      (∀ g : G, Isometry (fun x : X => g • x)) →
      (∀ K : Set X, IsCompact K →
        Set.Finite {g : G | ∃ x ∈ K, g • x ∈ K}) →
      (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ y ∈ K, g • y = x) →
      (∃ γ : ℝ → X, Isometry γ ∧ ¬ boundsFlat γ (Set.Ici 0)) →
      ∃ (γ : ℝ → X) (g : G) (τ : ℝ),
        Isometry γ ∧ 0 < τ ∧ (∀ t : ℝ, g • γ t = γ (t + τ)) ∧
        ∀ w : ℝ, 0 < w → ¬ boundsFlat γ (Set.Icc 0 w) := by
  sorry

end OMA.S_mo_365576
