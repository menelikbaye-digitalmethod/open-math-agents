import Mathlib

/-!
# An upper bound for visibility along circular arcs in Pólya's orchard

Source: https://mathoverflow.net/questions/224015

The trees are disks of radius r about the nonzero points of the integer lattice.
A circular arc starting at the origin has the parametrization z (exp(i t θ) - 1)
for 0 ≤ t ≤ 1, with arbitrary center -z and signed angle θ. Every unobstructed
endpoint has distance at most 400 / min(r,1)³ from the origin. This gives a
quantitative upper bound for the function B(r) asked for in the question.
-/

namespace OMA.S_mo_224015

noncomputable def arc (z : ℂ) (θ t : ℝ) : ℂ :=
  z * (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) - 1)

theorem main : ∀ (r : ℝ), 0 < r → ∀ (z : ℂ) (θ : ℝ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 →
      r ≤ ‖arc z θ t - ((i : ℂ) + (j : ℂ) * Complex.I)‖) →
    ‖arc z θ 1‖ ≤ 400 / (min r 1) ^ 3 := by
  sorry

end OMA.S_mo_224015
