import Mathlib

/-!
# Square Peg Problem and curve density

Source: https://mathoverflow.net/questions/303653
Credit: @pankajarm

What is stated: the question lets C be the set of closed curves S^1 -> R^2 and CS the subset of
those curves for which the Square Peg Problem holds (the curve passes through the four vertices of
a square), and asks whether CS is dense in C. The Lean statement says yes: for every Jordan curve
`γ` (a continuous injective map from the unit circle `Circle` to the plane `ℂ`) and every `ε > 0`
there is a Jordan curve `γ'` with `dist (γ' z) (γ z) < ε` for all `z` on the circle, whose image
contains the four vertices `c + u`, `c + i u`, `c - u`, `c - i u` of a square with centre `c` and
half-diagonal `u ≠ 0`.
Reading choices: the plane is `ℂ` with its Euclidean distance and S^1 is Mathlib's unit circle
`Circle`. As in the Square Peg Problem, the curves are simple closed curves (continuous and
injective); both the given curve and the approximating curve are of this kind. Density is taken
in the topology of uniform convergence (the sup distance between the two parametrised curves is
below `ε`). The inscribed square is nondegenerate (`u ≠ 0`); its four vertices are listed in
cyclic order around the square, and no cyclic order along the curve is required.
Asks left out: the request for further results in this direction (literature).
How it is settled: proved in the proof file, by an explicit small vertical (or horizontal) shear
of the plane that moves four nearby points of the curve onto the vertices of a small square.
-/

namespace OMA.S_mo_303653

theorem main : ∀ γ : Circle → ℂ, Continuous γ → Function.Injective γ → ∀ ε : ℝ, 0 < ε →
    ∃ γ' : Circle → ℂ, Continuous γ' ∧ Function.Injective γ' ∧ (∀ z, dist (γ' z) (γ z) < ε) ∧
      ∃ c u : ℂ, u ≠ 0 ∧ c + u ∈ Set.range γ' ∧ c + Complex.I * u ∈ Set.range γ' ∧
        c - u ∈ Set.range γ' ∧ c - Complex.I * u ∈ Set.range γ' := by sorry

end OMA.S_mo_303653
