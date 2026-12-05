import Mathlib

/-!
# Smooth functions whose nodal sets converge to the graph of the absolute value

Source: https://mathoverflow.net/questions/392519
Credit: @t1c1

The asker seeks smooth f_n : R^2 -> R whose nodal sets N_n = f_n^(-1)(0) converge to the graph
{x2 = |x1|}, with |grad f_n| = 1 on N_n and (Hess f_n)(grad f_n) = 0 on N_n. `main` states that
such a sequence exists. Points of R^2 are pairs `p : ℝ × ℝ`; `d1`, `d2` are the partial derivatives
(`deriv` of the coordinate sections); (Hess f)(grad f) is written out in coordinates, its i-th
component being the sum over j of d_j (d_i f) * d_j f; smooth means `ContDiff ℝ ∞`; convergence of
the nodal sets is Hausdorff convergence (`Metric.hausdorffEDist` for the product metric on `ℝ × ℝ`,
which is equivalent to the Euclidean metric).
-/

namespace OMA.S_mo_392519

open Filter Topology
open scoped ContDiff

/-- Partial derivative in the first coordinate. -/
noncomputable def d1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => f (s, p.2)) p.1

/-- Partial derivative in the second coordinate. -/
noncomputable def d2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => f (p.1, s)) p.2

theorem main : ∃ f : ℕ → ℝ × ℝ → ℝ,
    (∀ n, ContDiff ℝ ∞ (f n)) ∧
    Tendsto (fun n => Metric.hausdorffEDist (f n ⁻¹' {0}) {p : ℝ × ℝ | p.2 = |p.1|}) atTop (𝓝 0) ∧
    (∀ n p, f n p = 0 → d1 (f n) p ^ 2 + d2 (f n) p ^ 2 = 1) ∧
    (∀ n p, f n p = 0 →
      d1 (d1 (f n)) p * d1 (f n) p + d2 (d1 (f n)) p * d2 (f n) p = 0 ∧
      d1 (d2 (f n)) p * d1 (f n) p + d2 (d2 (f n)) p * d2 (f n) p = 0) := by
  sorry

end OMA.S_mo_392519
