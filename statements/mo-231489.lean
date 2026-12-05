import Mathlib

/-! # Does the tensor bundle of a compact manifold have a bounded geometry?
Source: https://mathoverflow.net/questions/231489

Counterexample test (the necessary completeness condition): use the compact flat
circle ℝ/ℤ of circumference one. In its global parallel unit coframe e, every
symmetric 2-tensor at x has the form a (e ⊗ e); its tensor norm is |a| and
positive definiteness is exactly a > 0. Thus the tensor metric with the
Levi-Civita horizontal distribution is dx² + da². Its distance on the open
half-cylinder is the restriction of the Euclidean product distance: a shortest
circle arc and the straight segment between the coefficients can be traversed
simultaneously and the segment stays positive. Bounded geometry would in
particular imply completeness of this metric space. -/
namespace OMA.S_mo_231489

abbrev TensorCylinder := WithLp 2 (AddCircle (1 : ℝ) × ℝ)

def positiveTensors : Set TensorCylinder := {p | 0 < p.ofLp.2}

theorem main : IsComplete positiveTensors := by sorry

end OMA.S_mo_231489
