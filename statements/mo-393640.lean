import Mathlib

namespace OMA.S_mo_393640

/-- Vertex sets of Delaunay cells of the fixed integer lattice: the sets of
all lattice points closest to some real center in the given quadratic form. -/
def delaunay (q : ℝ × ℝ → ℝ) : Set (Set (ℤ × ℤ)) :=
  {S | ∃ c : ℝ × ℝ, S = {p : ℤ × ℤ | ∀ z : ℤ × ℤ,
    q ((p.1 : ℝ) - c.1, (p.2 : ℝ) - c.2) ≤
    q ((z.1 : ℝ) - c.1, (z.2 : ℝ) - c.2)}}

/-- Title: Linear forms and the second Voronoi decomposition
Source: https://mathoverflow.net/questions/393640

There is no uniform bound on the number of second Voronoi strata meeting
such a cone, even in dimension two with two real generators and with the
only maximal minor fixed at 2. Points of the positive span of the two
rank-one forms have as many distinct Delaunay decompositions as desired.
Delaunay decompositions are compared on the fixed lattice, as in the
second Voronoi decomposition before quotienting by changes of basis. -/
theorem main : ∀ B : ℕ, ∃ u v : ℝ × ℝ, u.1 * v.2 - u.2 * v.1 = 2 ∧
    ∃ a b : Fin B → ℝ, (∀ i, 0 < a i ∧ 0 < b i) ∧
    Function.Injective (fun i => delaunay (fun x =>
      a i * (u.1 * x.1 + u.2 * x.2)^2 + b i * (v.1 * x.1 + v.2 * x.2)^2)) := by
  sorry

end OMA.S_mo_393640
