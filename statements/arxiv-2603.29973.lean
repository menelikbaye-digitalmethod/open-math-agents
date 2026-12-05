import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OMA.S_arxiv_2603_29973

noncomputable def trinomial (n : ℕ) (b c : ℤ) : ℤ :=
  ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ n).coeff n

noncomputable def term (a b c d e f : ℤ) (z : ℝ) (k : ℕ) : ℝ :=
  ((a : ℝ) * (k : ℝ) + (b : ℝ)) * (Nat.choose (2 * k) k : ℝ) *
    (trinomial k c d : ℝ) * (trinomial (2 * k) e f : ℝ) / z ^ k

/-- The three Ramanujan-type series in Sun's Conjecture 2.1. -/
theorem main :
    HasSum (term 24 5 1 (-12) 8 (-3) ((76 : ℝ) ^ 2))
      (Real.sqrt (38 * (120 + 73 * Real.sqrt 3)) / (6 * Real.pi)) ∧
    HasSum (term 585 136 8 (-9) 7 (-9) (-((85 : ℝ) ^ 2)))
      (85 * Real.sqrt 255 / (6 * Real.pi)) ∧
    HasSum (term 16 3 19 (-20) 9 (-5) (-((202 : ℝ) ^ 2)))
      (43 * Real.sqrt 101 / (75 * Real.pi)) := by
  sorry

end OMA.S_arxiv_2603_29973
