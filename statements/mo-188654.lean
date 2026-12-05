import Mathlib

/-!
# A weak form of Sendov's conjecture (radius `√2`)

Source: https://mathoverflow.net/questions/188654
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (BigM). Suppose `p` is a polynomial of degree `n` all of whose roots `z_1, ..., z_n` lie in
the unit disk. Show that every disk of radius `√2` centered at a root `z_k` contains a critical point
of `p` (a root of `p'`). Sendov's conjecture asks the same with radius `1`; the radius-`√2` version
follows from known results (for instance Bojanov, Rahman and Szynal proved radius `1.08` for every
degree, and the asker mentions radius `2^{1/n}`), and the question asks for a simple proof.

Conventions.
* `p : ℂ[X]` with `2 ≤ natDegree p`: for degree `1` the derivative is a nonzero constant and there
  are no critical points, so the statement needs degree at least `2` (as the question implicitly
  assumes). The unit disk is the closed disk `‖z‖ ≤ 1`.
* Roots are taken from `Polynomial.roots` (with multiplicity, which does not matter here); the
  critical points are the roots of `derivative p`.
-/

namespace OMA.S_mo_188654

open Polynomial

/-- If all roots of a complex polynomial of degree at least `2` lie in the closed unit disk, then
every root has a critical point within distance `√2`. -/
theorem main : ∀ p : ℂ[X], 2 ≤ p.natDegree → (∀ z ∈ p.roots, ‖z‖ ≤ 1) →
    ∀ z ∈ p.roots, ∃ w ∈ (derivative p).roots, ‖z - w‖ ≤ Real.sqrt 2 := by
  sorry

end OMA.S_mo_188654
