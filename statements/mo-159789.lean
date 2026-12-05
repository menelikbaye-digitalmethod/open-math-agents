import Mathlib

/-! # Gradient descent-like optimization on a convex landscape with noisy sampling
https://mathoverflow.net/questions/159789

Minimax mean Euclidean error with independent standard Gaussian noise. For a total
budget k, Rule (k-1) makes k-1 preliminary queries and guess is the kth query.
Relative to iid standard normal transcript coordinates, each conditional log likelihood
ratio is y*m-m^2/2. The center achieves radius R pathwise; no rule beats it uniformly. -/
namespace OMA.S_mo_159789
open MeasureTheory ProbabilityTheory
open scoped ENNReal
abbrev Plane := EuclideanSpace ℝ (Fin 2)
structure Rule (k : ℕ) where
  query : (i : Fin k) → (Fin i.val → ℝ) → Plane
  mq : ∀ i, Measurable (query i)
  guess : (Fin k → ℝ) → Plane
  mg : Measurable guess
noncomputable def base (k : ℕ) := Measure.pi (fun _ : Fin k => gaussianReal 0 1)
noncomputable def weight {k : ℕ} (s : Rule k) (f : Plane → ℝ) (y : Fin k → ℝ) : ℝ :=
  Real.exp (∑ i, let m := f (s.query i (fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩)); y i * m - m^2/2)
noncomputable def risk {k : ℕ} (s : Rule k) (f : Plane → ℝ) (h : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (weight s f y * dist (s.guess y) h) ∂base k
theorem main : ∀ (k : ℕ) (_ : 0 < k) (c a b : Plane) (R : ℝ), 0 < R → dist c a ≤ R → dist c b ≤ R → dist a b = 2*R →
 (∃ s : Rule (k-1), ∀ h, dist c h ≤ R → ∀ y, dist (s.guess y) h ≤ R) ∧
 ∀ (s : Rule (k-1)) (r : ℝ), 0 ≤ r → r < R → ∃ (f : Plane → ℝ) (h : Plane), StrictConvexOn ℝ Set.univ f ∧ Continuous f ∧ IsMinOn f Set.univ h ∧ dist c h ≤ R ∧ ENNReal.ofReal r < risk s f h := by sorry
end OMA.S_mo_159789
