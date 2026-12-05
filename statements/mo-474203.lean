import Mathlib

/-! Source: https://mathoverflow.net/questions/474203
A rectifiable path admits a constant-speed parametrization on the unit interval.
A leg may also use an upper bound for its speed. This leaves the infimum unchanged:
arclength parametrizations attain the true charge, while an upper speed bound can
only increase it. A finite chain allows concatenation of parametrized legs. -/
namespace OMA.S_mo_474203
open Set MeasureTheory Metric
open scoped NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def times (S : Set E) (f : ℝ → E) := Icc (0:ℝ) 1 ∩ f ⁻¹' S
def cost (S : Set E) (f : ℝ → E) (c : ℝ≥0) : ℝ := c * (volume (times S f)).toReal
inductive Route (Ω S : Set E) (base : E) : E → ℝ → Prop
| start (hb : base ∈ Ω) : Route Ω S base base 0
| step {x k} (prev : Route Ω S base x k) (f : ℝ → E) (c : ℝ≥0)
    (lip : LipschitzOnWith c f (Icc 0 1)) (inside : MapsTo f (Icc 0 1) Ω)
    (src : f 0 = x) : Route Ω S base (f 1) (k + cost S f c)
def ell (Ω S : Set E) (base x : E) := sInf {k : ℝ | Route Ω S base x k}
/-- The first conclusion is the uniform local estimate. The last conclusion rules
out every global Euclidean Lipschitz constant, even in a bounded planar domain. -/
theorem main :
    (∀ (n : ℕ) (Ω S : Set (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n)),
      IsOpen Ω → IsOpen S → S ⊆ Ω → b ∈ Ω →
      (∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ LipschitzOnWith 1 (ell Ω S b) (ball x r)) ∧
      (∀ x ∈ Ω, ‖fderiv ℝ (ell Ω S b) x‖ ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (ell Ω S b) x) ∧
      (∀ᵐ x ∂volume.restrict (Ω \ S), fderiv ℝ (ell Ω S b) x = 0) ∧
      (∀ x ∈ Ω \ closure S, fderiv ℝ (ell Ω S b) x = 0)) ∧
    (∃ (Ω S : Set ℂ) (b : ℂ), IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      IsOpen S ∧ S ⊆ Ω ∧ b ∈ Ω \ S ∧ ∀ C : ℝ≥0, ¬ LipschitzOnWith C (ell Ω S b) Ω) := by sorry
end
end OMA.S_mo_474203
