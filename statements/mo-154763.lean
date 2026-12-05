import Mathlib
/-! # Sufficient statistics and isometries
https://mathoverflow.net/questions/154763
-/
namespace OMA.S_mo_154763
open Set
open scoped ContDiff
abbrev E := BoundedContinuousFunction ℕ ℝ
noncomputable def U : Set E := Metric.ball 0 (Real.pi / 6)
noncomputable def angle (x : E) (n : ℕ) := Real.pi / 6 + x n
noncomputable def w (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
noncomputable def mass (x : E) (n : ℕ) (b : Bool) := w n * (if b then Real.sin (angle x n) else Real.cos (angle x n))^2
noncomputable def dm (x v : E) (n : ℕ) (b : Bool) := w n * (if b then 1 else -1) * 2 * Real.sin (angle x n) * Real.cos (angle x n) * v n
noncomputable def fisher (x v z : E) := ∑' n, (∑ b : Bool, dm x v n b * dm x z n b / mass x n b)
/-- Any smooth Fisher self-isometry of this countably supported statistical model must at least be implementable by a parameter-independent randomized statistic. -/
theorem main : ∀ F G : E → E, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → MapsTo F U U → MapsTo G U U → LeftInvOn G F U → LeftInvOn F G U → (∀ x ∈ U, ∀ v z, fisher (F x) (fderiv ℝ F x v) (fderiv ℝ F x z) = fisher x v z) → ∃ K : ℕ → Bool → ℕ → Bool → ℝ, (∀ n b m c, 0 ≤ K n b m c) ∧ (∀ n b, (∑' m, ∑ c, K n b m c) = 1) ∧ ∀ x ∈ U, ∀ m c, HasSum (fun n => ∑ b, mass x n b * K n b m c) (mass (F x) m c) := by sorry
end OMA.S_mo_154763
