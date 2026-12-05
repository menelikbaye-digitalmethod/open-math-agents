import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed points of the real Möbius transformation

Xavier Guitart, Marc Masdeu, and Xavier Xarles, *A quaternionic construction of
p-adic singular moduli*, Section 4, displayed fixed-point formula before Lemma 4.1.
https://arxiv.org/abs/2010.06898

The two real endpoints of the hyperbolic matrix are computed in the affine chart.
A nonzero lower-left entry rules out the point at infinity.
-/
namespace OMA.S_arxiv_2010_06898

theorem main : ∀ (a b c d : ℝ), a * d - b * c = 1 → c ≠ 0 →
    0 < (d - a)^2 + 4 * b * c → ∀ x : ℝ,
    (c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) = x) ↔
      x = (a - d + Real.sqrt ((d - a)^2 + 4 * b * c)) / (2 * c) ∨
      x = (a - d - Real.sqrt ((d - a)^2 + 4 * b * c)) / (2 * c) := by
  sorry

end OMA.S_arxiv_2010_06898
