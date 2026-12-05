import Mathlib

/-! # Geometrical meaning of spaces that possess the weak* uniform Kadec-Klee property

Positive examples: the duals of finite-dimensional real normed spaces.
Source: https://mathoverflow.net/questions/429072
-/
namespace OMA.S_mo_429072
open Filter Topology

/-- A uniform radial gap for weak-star limits of separated sequences in the dual ball.
The common lower bound `r > ε` expresses that the separation constant exceeds `ε`. -/
def UniformWeakStarKK (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : ℕ → E →L[ℝ] ℝ) (f : E →L[ℝ] ℝ),
      (∀ n, ‖u n‖ ≤ 1) →
      (∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
      (∃ r : ℝ, ε < r ∧ ∀ m n : ℕ, m ≠ n → r ≤ dist (u m) (u n)) →
      ‖f‖ < 1 - δ

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E], UniformWeakStarKK E := by sorry
end OMA.S_mo_429072
