import Mathlib

/-!
# Normal component of the Dirichlet eigenfunction gradient near the boundary

Source: https://mathoverflow.net/questions/203788 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

A positive Dirichlet eigenfunction on a smooth bounded domain is smooth up to
the boundary. We use smooth extensions of the eigenfunction and signed distance
near the boundary. The signed distance agrees with the interior distance and
has unit gradient in a two-sided collar. The question supplies the facts that
the residual field is smooth near the boundary and vanishes on it. The bound
is in the actual distance to the boundary and is uniform along that boundary.
-/

namespace OMA.S_mo_203788
open Set Metric
open scoped ContDiff RealInnerProductSpace Laplacian Gradient

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def residual {n : ℕ} (φ d : Space n → ℝ) (x : Space n) : Space n :=
  gradient φ x - ‖gradient φ x‖ • gradient d x

structure BoundaryData {n : ℕ} (Ω U : Set (Space n)) (φ d : Space n → ℝ) : Prop where
  domain_open : IsOpen Ω
  domain_bounded : Bornology.IsBounded Ω
  collar_open : IsOpen U
  collar_contains : frontier Ω ⊆ U
  smooth_function : ContDiffOn ℝ ∞ φ (Ω ∪ U)
  smooth_distance : ContDiffOn ℝ ∞ d U
  eigenfunction : ∃ eigenvalue > (0 : ℝ), ∀ x ∈ Ω, 0 < φ x ∧ -(Δ φ) x = eigenvalue * φ x
  boundary_values : ∀ x ∈ frontier Ω, φ x = 0 ∧ residual φ d x = 0
  agrees_with_distance : ∀ x ∈ Ω ∩ U, d x = infDist x (frontier Ω)
  unit_normal : ∀ x ∈ U, ‖gradient d x‖ = 1
  smooth_residual : ContDiffOn ℝ 2 (residual φ d) U

def DecaysAtOrder {n : ℕ} (Ω : Set (Space n)) (φ d : Space n → ℝ) (p : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Ω, infDist x (frontier Ω) < r →
    abs (inner ℝ (residual φ d x) (gradient d x)) ≤ C * (infDist x (frontier Ω))^p

theorem main : ∀ n : ℕ, 0 < n → ∀ Ω U : Set (Space n), ∀ φ d : Space n → ℝ,
    BoundaryData Ω U φ d → ∃ p : ℕ, 0 < p ∧ DecaysAtOrder Ω φ d p := by
  sorry

end OMA.S_mo_203788
