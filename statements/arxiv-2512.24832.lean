import Mathlib

namespace OMA.S_arxiv_2512_24832

/-- Points of the Poincaré unit disk for the plane of curvature `-1`. -/
abbrev Disk := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 < 1}

/-- Hyperbolic distance in the Poincaré disk. -/
noncomputable def hyperbolicDistance (p q : Disk) : ℝ :=
  Real.arcosh
    (1 + 2 * ((p.val.1 - q.val.1) ^ 2 + (p.val.2 - q.val.2) ^ 2) /
      ((1 - p.val.1 ^ 2 - p.val.2 ^ 2) * (1 - q.val.1 ^ 2 - q.val.2 ^ 2)))

/-- Maximum number of touching pairs of diameter-`d` circles.
The indices in a pair are ordered to count each contact once. -/
noncomputable def maxContacts (d : ℝ) (n : ℕ) : ℕ :=
  sSup {e | ∃ centers : Fin n → Disk,
    (∀ (i j : Fin n), i ≠ j → d ≤ hyperbolicDistance (centers i) (centers j)) ∧
    e = {ij : Fin n × Fin n | ij.1 < ij.2 ∧
      hyperbolicDistance (centers ij.1) (centers ij.2) = d}.ncard}

/-- Edge length of the order-seven triangular tiling.
For a hyperbolic equilateral triangle of angle `α` and side `d`,
the cosine rule gives `cos α = cosh d / (1 + cosh d)`. -/
noncomputable def orderSevenDiameter : ℝ :=
  let a := Real.cos (2 * Real.pi / 7)
  Real.arcosh (a / (1 - a))

/-- The limit of the maximal contacts per vertex, written as a supremum
using superadditivity and Fekete's lemma, as in Section 2. -/
noncomputable def contactDensity (d : ℝ) : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ r = (maxContacts d n : ℝ) / n}

/-- Conjectures 2.5 and 2.6 of Sagmeister and Swanepoel. The order-seven
triangular tiling maximizes contacts for every positive number of circles
and strictly maximizes the limiting number of contacts per circle.
Source: https://arxiv.org/html/2512.24832v1 -/
theorem main :
    (∀ (n : ℕ), 0 < n → ∀ d : ℝ, 0 < d →
      maxContacts d n ≤ maxContacts orderSevenDiameter n) ∧
    (∀ d : ℝ, 0 < d → d ≠ orderSevenDiameter →
      contactDensity d < contactDensity orderSevenDiameter) := by
  sorry

end OMA.S_arxiv_2512_24832
