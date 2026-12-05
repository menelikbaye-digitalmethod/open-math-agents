import Mathlib

/-!
# Closure of the space of holomorphic functions on the open disk in $\mathbb{C}$ with respect to a Hardy-space-like semi-norm

Source: https://mathoverflow.net/questions/339798
Credit: @pankajarm

What is stated: question (1), answered yes. There is a function `f` holomorphic on the open unit
disk (namely `1 / (1 - z) ^ 2`) for which the quantity inside the asker's semi-norm,
`(1 - r) * ∫ t in 0..1, |f (r e^{2 pi i t})| ^ 2`, tends to `+∞` as `r` increases to `1`. So the
limit defining the semi-norm is not a finite number, `f` is not among the functions of finite
semi-norm, and hence it is a function of `A(D)` that is not in `H(D)`.
Reading choices: `A(D)` is rendered as functions `ℂ → ℂ` that are complex differentiable on the open
unit ball (values outside the disk are irrelevant: only points of modulus `r < 1` are used). The
limit `r ↑ 1` is the left neighbourhood filter `nhdsWithin 1 (Set.Iio 1)`. Not being in `H(D)` is
read as: the limit defining the semi-norm is not finite (here it is `+∞`, stated as `atTop`), since
`H(D)` is built from the functions of finite semi-norm only.
Asks left out: question (2) on density, question (3) on digital functions and the final question on
sets with a natural density are not covered.
How it is settled: proved in the proof file with `f z = 1 / (1 - z) ^ 2`, bounding the integral
from below on the arc `0 ≤ t ≤ (1 - r) / (2 pi)`, where `|1 - z| ≤ 2 (1 - r)`.
-/

namespace OMA.S_mo_339798

theorem main : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    Filter.Tendsto
      (fun r : ℝ => (1 - r) *
        ∫ t in (0:ℝ)..1, ‖f (r * Complex.exp (2 * Real.pi * t * Complex.I))‖ ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by sorry

end OMA.S_mo_339798
