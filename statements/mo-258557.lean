import Mathlib

/-!
# Around Brunn-Minkowski inequality

Source: https://mathoverflow.net/questions/258557
Credit: @xor2k

The question recalls the Brunn-Minkowski inequality and then reads:
  Suppose now that $A$ is star-shaped about the origin. It can be described from a function
  $f:S^{d-1}\rightarrow(0,+\infty)$ by
  $$A=A^f:=\{r\omega\,|\,\omega\in S^{d-1},\,0\le r<f(\omega)\}.$$
  If $A^g$ is star-shaped too, we can define another 'sum' by $A^f\oplus A^g:=A^{f+g}$.
  [...]
  Question: How does ${\rm vol}(A)^{1/d}+{\rm vol}(B)^{1/d}$ compare with means (say arithmetic or
  geometric) of ${\rm vol}(A+B)^{1/d}$ and ${\rm vol}(A\oplus B)^{1/d}$ ?
  The case with $B=A+v$ suggests that if an inequality holds true, it must be of the form
  $${\rm mean}({\rm vol}(A+B)^{1/d},{\rm vol}(A\oplus B)^{1/d})\le{\rm vol}(A)^{1/d}+{\rm vol}(B)^{1/d}.$$

What is stated: the candidate inequality of the last sentence with the geometric mean, for all
dimensions d >= 1 and all star-shaped domains A = A^f, B = A^g. Of the two means named in the
question the geometric mean is the smaller one, so this is the weaker of the two candidate
inequalities (the one with the arithmetic mean implies it).

Conventions:
* R^d is `EuclideanSpace ℝ (Fin d)` with its Lebesgue measure `volume`; S^{d-1} is the unit sphere
  `Metric.sphere 0 1`, and f, g are functions on it with positive values.
* f and g are assumed continuous (a hypothesis the question does not spell out; it only makes the
  statement weaker, and it makes A^f an open domain).
* A + B is the Minkowski sum (pointwise sum of sets); A ⊕ B = A^{f+g} with `f + g` pointwise.
* Volumes are taken in `ℝ≥0∞` and the powers `x ^ (1/d)` and the square root `x ^ (1/2)` of the
  geometric mean are the real powers `ENNReal.rpow`.
-/

open MeasureTheory
open scoped Pointwise

namespace OMA.S_mo_258557

/-- The unit sphere `S^{d-1}` of `ℝ^d`. -/
abbrev Sph (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1

/-- The star-shaped domain `A^f = {r ω | ω ∈ S^{d-1}, 0 ≤ r < f ω}`. -/
def starDomain {d : ℕ} (f : Sph d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ ω : Sph d, ∃ r : ℝ, 0 ≤ r ∧ r < f ω ∧ x = r • (ω : EuclideanSpace ℝ (Fin d))}

/-- The candidate inequality with the geometric mean:
`sqrt (vol(A+B)^{1/d} * vol(A ⊕ B)^{1/d}) ≤ vol(A)^{1/d} + vol(B)^{1/d}`. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d → ∀ f g : Sph d → ℝ, (∀ ω, 0 < f ω) → (∀ ω, 0 < g ω) →
      Continuous f → Continuous g →
      (volume (starDomain f + starDomain g) ^ (1 / (d : ℝ)) *
          volume (starDomain (f + g)) ^ (1 / (d : ℝ))) ^ (1 / 2 : ℝ) ≤
        volume (starDomain f) ^ (1 / (d : ℝ)) + volume (starDomain g) ^ (1 / (d : ℝ)) := by
  sorry

end OMA.S_mo_258557
