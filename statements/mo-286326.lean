import Mathlib

/-! Source: https://mathoverflow.net/questions/286326
Formalization credit: @brownjasonlee. In dimension n+1, the question
takes the volume of the entire closed parallel neighborhood. Its proposed
normalizers both fail even at fixed positive radius. For the outer layer
alone the proposed mixed normalizer gives a uniform upper estimate. -/
namespace OMA.S_mo_286326
open Metric MeasureTheory Filter
open scoped Topology
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
def V (n : ℕ) (a : ℝ) := volume.real (closedBall (0:E n) a)
def parallel (n : ℕ) (a δ : ℝ) := volume.real (cthickening δ (closedBall (0:E n) a))
def scale (n : ℕ) (a δ : ℝ) := δ * V n a ^ ((n:ℝ)/(n+1)) + δ^(n+1)
theorem main : ∀ n : ℕ,
    (∀ a : ℝ, 0 < a →
      Tendsto (fun δ => parallel n a δ / δ) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ => parallel n a δ / scale n a δ) (𝓝[>] 0) atTop) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ a δ : ℝ, 0 ≤ a → 0 < δ →
      parallel n a δ - V n a ≤ C * scale n a δ) := by sorry
end
end OMA.S_mo_286326
