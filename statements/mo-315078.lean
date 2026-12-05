import Mathlib

/-!
# Weak self-similarity of the Mandelbrot set

Source: https://mathoverflow.net/questions/315078 (Sebastien Palcoux, 2018-11-11; CC BY-SA).
Credit: @Toolbloxindex

“Is the Mandelbrot set weakly self-similar?” For every point of the Mandelbrot set there
is a positive threshold such that every patch about that point with positive radius at
most the threshold is the image, under a similarity of the plane, of a patch about some
point of the set with radius at least the threshold.

Conventions: The Euclidean plane is `ℂ` with its standard distance. The Mandelbrot set
consists of complex parameters `c` for which the range of the orbit of `0` under
`z ↦ z ^ 2 + c` is `Bornology.IsBounded`. Iteration is indexed by `ℕ`, with the zeroth
iterate equal to the identity. Radii are real and `B(z,r)` is the open `Metric.ball`.
A similarity is a `DilationEquiv` of the plane, allowing either orientation and any
positive ratio, including one. A patch is an intersection of sets, and the equality
compares its `Set.image` under the similarity with the target patch.

Not stated here: The conditional follow-up asking for a single positive lower bound
on the thresholds for all points.
-/

namespace OMA.S_mo_315078

open Function

/-- The complex parameters for which the quadratic map has a bounded orbit of zero. -/
def mandelbrotSet : Set ℂ :=
  {c | Bornology.IsBounded (Set.range fun n : ℕ => (fun z : ℂ => z ^ 2 + c)^[n] 0)}

/-- Every sufficiently small positive-radius patch is a similarity image of a patch
whose radius is at least the threshold chosen for the target point. -/
def WeaklySelfSimilar (F : Set ℂ) : Prop :=
  ∀ x : ℂ, (x ∈ F →
    ∃ εx > (0 : ℝ), ∀ ε : ℝ, ((0 < ε ∧ ε ≤ εx) →
      ∃ y ∈ F, ∃ ε' ≥ εx, ∃ s : ℂ ≃ᵈ ℂ,
        s '' (F ∩ Metric.ball y ε') = F ∩ Metric.ball x ε))

theorem main : WeaklySelfSimilar mandelbrotSet := by sorry

end OMA.S_mo_315078
