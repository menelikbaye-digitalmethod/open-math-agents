import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unbounded least periods for smooth planar billiards

Source: https://mathoverflow.net/questions/458920 (XYC)
Credit: @OriRune
-/

namespace OMA.S_mo_458920

open Set
open scoped ContDiff RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def direction (a b : Plane) : Plane :=
  ‖b - a‖⁻¹ • (b - a)

/-- Reflect velocity `v` across the line spanned by the nonzero tangent `u`. -/
noncomputable def reflect (u v : Plane) : Plane :=
  (2 * ⟪v, u⟫ / ‖u‖ ^ 2) • u - v

/-- The collision sequence has least period `n` in position and outgoing direction. -/
def HasBilliardOrbit (D : Set Plane) (γ : ℝ → Plane) (n : ℕ) : Prop :=
  ∃ (x : ℕ → Plane) (t : ℕ → ℝ),
    Function.Periodic x n ∧
    (∀ i, x i = γ (t i) ∧ x i ≠ x (i + 1) ∧ openSegment ℝ (x i) (x (i + 1)) ⊆ D) ∧
    (∀ i, let u := deriv γ (t (i + 1))
          let v := direction (x i) (x (i + 1))
          (∀ c : ℝ, v ≠ c • u) ∧ direction (x (i + 1)) (x (i + 2)) = reflect u v) ∧
    ∀ k : ℕ, 0 < k → k < n →
      ¬ (x k = x 0 ∧ direction (x k) (x (k + 1)) = direction (x 0) (x 1))

theorem main :
    ∀ (D : Set Plane) (γ : ℝ → Plane),
      IsOpen D → IsConnected D → Bornology.IsBounded D →
      ContDiff ℝ ∞ γ → Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
      (∀ t, deriv γ t ≠ 0) → Set.range γ = frontier D →
      ∀ N : ℕ, 0 < N → ∃ n : ℕ, N ≤ n ∧ HasBilliardOrbit D γ n := by
  sorry

end OMA.S_mo_458920
