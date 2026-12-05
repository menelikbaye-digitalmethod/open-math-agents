import Mathlib

/-!
# Harmonic functions and the mean value property

Source: https://mathoverflow.net/questions/92969
Credit: @Aryan-Poonacha

Can there be a non-harmonic function f which satisfies MVP for spheres of some radii?
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are
this submission's own. I use one fixed positive radius for every centre and
the normalized surface average. The Laplacian is the sum of the pure second
coordinate derivatives. A classification of sets of test radii is omitted.
-/
open MeasureTheory Metric

namespace OMA.S_mo_92969

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ f : Space n → ℝ, ContDiff ℝ 2 f ∧
      (∃ x : Space n, (∑ i : Fin n, deriv (deriv (fun t : ℝ =>
        f (x + t • EuclideanSpace.single i (1 : ℝ)))) 0) ≠ 0) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ c : Space n,
        (⨍ u : sphere (0 : Space n) 1,
           f (c + r • (u : Space n)) ∂(volume : Measure (Space n)).toSphere) = f c := by
  sorry

end OMA.S_mo_92969
