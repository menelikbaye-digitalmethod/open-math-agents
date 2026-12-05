import Mathlib

namespace OMA.S_mo_157536

/-- Source: https://mathoverflow.net/questions/157536
In the flat linear model, a straight line starting in every subspace and
with velocity in every subspace remains in their intersection, with constant
velocity. This captures the linear-coordinate example behind simultaneous
total geodesy; Riemannian exponential maps and compact manifolds are not
formalized. -/
theorem main : ∀ (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (W : I → Submodule ℝ E) (x v : E) (hx : ∀ i, x ∈ W i) (hv : ∀ i, v ∈ W i),
    (∀ t : ℝ, ∀ i, x + t • v ∈ W i) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t) := by
  sorry

end OMA.S_mo_157536
