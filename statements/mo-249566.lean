import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concavity of a function implicitly defined by a polynomial

Source: https://mathoverflow.net/questions/249566
Credit: @yhay81

The question considers the system `f_j^2 = x_j^2 ∑_i A_ij f_i` (`j = 1, ..., n`) with constants
`A_ij ≥ 0` and `x_j > 0`, which has a unique positive solution `f`, and asks under which
conditions on the `A_ij` each `f_j` is a log-concave or quasi-concave function of `x`.

A comment on the question (by fedja) shows that quasi-concavity fails in general: for `n = 2`
with `A_11 = 2`, `A_21 = 1`, `A_12 = 0`, `A_22 = 1`, the system reads
`f^2 = x^2 (2f + g)`, `g^2 = y^2 g`, and its solution is `f = x (x + √(x^2 + y^2))`, which is
not quasi-concave.

That comment is stated here: (1) for `x, y > 0`, a pair `F, G > 0` solves this system exactly
when `G = y^2` and `F = x (x + √(x^2 + y^2))`; (2) the function
`(x, y) ↦ x (x + √(x^2 + y^2))` is not quasi-concave on the open positive quadrant
(`QuasiconcaveOn` is Mathlib's: every superlevel set is convex).

Not stated here: the question itself (which conditions on the `A_ij` give log-concavity or
quasi-concavity), and log-concavity of this example.
-/

namespace OMA.S_mo_249566

/-- The `f`-component of the positive solution of fedja's system. -/
noncomputable def fSol (p : ℝ × ℝ) : ℝ := p.1 * (p.1 + Real.sqrt (p.1 ^ 2 + p.2 ^ 2))

/-- fedja's example: the positive solutions of `f^2 = x^2 (2f + g)`, `g^2 = y^2 g` are given by
`g = y^2`, `f = x (x + √(x^2 + y^2))`, and this `f` is not quasi-concave on the open positive
quadrant. -/
theorem main :
    (∀ x y F G : ℝ, 0 < x → 0 < y → 0 < F → 0 < G →
      ((F ^ 2 = x ^ 2 * (2 * F + G) ∧ G ^ 2 = y ^ 2 * G) ↔
        (G = y ^ 2 ∧ F = fSol (x, y)))) ∧
    ¬ QuasiconcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) fSol := by
  sorry

end OMA.S_mo_249566
