import Mathlib
/-! # Curvature of geodesic spheres
https://mathoverflow.net/questions/478154

Local coordinate estimate for the exponential map, generalized to any C³ map near zero and any pair of tangent vectors.
-/
namespace OMA.S_mo_478154
open Filter Topology
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
theorem main : ∀ (d : ℕ) (expP : E d → E d) (v w : E d),
    ContDiffAt ℝ 3 expP 0 →
    (fun t : ℝ => deriv (deriv (fun s : ℝ => expP (t • (Real.cos s • v + Real.sin s • w)))) 0) =O[𝓝 0] (fun t : ℝ => t) := by sorry
end OMA.S_mo_478154
