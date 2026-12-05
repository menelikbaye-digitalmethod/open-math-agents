import Mathlib

/-!
# Identifying a system of ODEs

Source: https://mathoverflow.net/questions/91463
Credit: @Andrei MF

Question (MathOverflow 91463, part 2). Let `x_1(t), ..., x_4(t)` be real, pairwise distinct at
`t = 0`, and satisfy `x_j' = m_j / q'(x_j) = m_j ∏_{k ≠ j} (x_j - x_k)⁻¹` with `m_j > 0`, where
`q(x) = ∏_j (x - x_j)`. Show that the points collide in finite time, i.e. the solution cannot
exist for all `t ≥ 0` with the `x_j` pairwise distinct.

`main` states exactly that: no family `x : ℝ → Fin 4 → ℝ` solves the system at every `t ≥ 0`
while keeping the four values pairwise distinct for all `t ≥ 0`.

Conventions: the solution is required to be differentiable at each `t ≥ 0` (as a function on `ℝ`)
with derivative given by the system there. Pairwise distinctness makes every denominator nonzero.
Parts 1 and 3 of the post (naming the system, and the general `n`-point case with rational
right-hand sides) are open-ended and are not formalized.
-/

namespace OMA.S_mo_91463

/-- Solutions of `x_j' = m_j / ∏_{k ≠ j} (x_j - x_k)` (with `m_j > 0`) cannot stay pairwise distinct
for all `t ≥ 0`. -/
theorem main : ∀ (m : Fin 4 → ℝ), (∀ j, 0 < m j) → ∀ x : ℝ → Fin 4 → ℝ,
    (∀ t : ℝ, 0 ≤ t → ∀ j, HasDerivAt (fun s => x s j)
      (m j / ∏ k ∈ Finset.univ.erase j, (x t j - x t k)) t) →
    ¬ ∀ t : ℝ, 0 ≤ t → Pairwise fun i j => x t i ≠ x t j := by
  sorry

end OMA.S_mo_91463
