import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A078797: mean square end-to-end displacement of square-lattice self-avoiding walks

Source: https://oeis.org/A078797
Credit: @speech115

The author's plot https://www.randomwalk.de/stw2d/sqdislim.pdf normalizes
A078797(n) by A046661(n) times n^(2ν). In two dimensions the predicted ν is
3/4; the vertical displacement of the plot is not used to fix an amplitude.
See also I. Jensen, https://arxiv.org/abs/cond-mat/0404728.
-/

namespace OMA.S_oeis_a078797

abbrev Point := ℤ × ℤ

/-- One endpoint per continuation of the current path, with multiplicity.
Earlier vertices exclude every revisit, including a return to the origin. -/
def endpointsFrom (p : Point) (earlier : List Point) : ℕ → List Point
  | 0 => [p]
  | k + 1 =>
    let neighbors : List Point :=
      [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]
    (neighbors.filter (fun q => !(earlier.contains q))).flatMap
      (fun q => endpointsFrom q (p :: earlier) k)

/-- Fix the first step to the east. Rotation preserves the squared displacement
and gives the same mean for each of the four first directions. -/
def endpoints : ℕ → List Point
  | 0 => [(0, 0)]
  | k + 1 => endpointsFrom (1, 0) [(0, 0)] k

def total (n : ℕ) : ℕ :=
  ((endpoints n).map fun p => p.1.natAbs ^ 2 + p.2.natAbs ^ 2).sum

/-- The predicted mean squared displacement grows as a positive constant times n^(3/2). -/
theorem main :
    ∃ A : ℝ, 0 < A ∧ Filter.Tendsto
      (fun n : ℕ => (total n : ℝ) / ((endpoints n).length * (n : ℝ) ^ (3 / 2 : ℝ)))
      Filter.atTop (nhds A) := by
  sorry

end OMA.S_oeis_a078797
