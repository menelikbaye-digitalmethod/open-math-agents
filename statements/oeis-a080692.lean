import Mathlib

/-!
# A080692: Determinant of M(n) with M(i,j) = min(|i-j|, i)

Source: https://oeis.org/A080692
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

a(n) = (-1)^(n+1) * det(M(n)) where M(n) is the n x n matrix M(i,j) = min(abs(i-j), i).
a(n) ~ 2^(n-1) * (c * (log(n) + gamma) - 1), where gamma is the Euler-Mascheroni constant.
Conjecture: c = 1/sqrt(2).
-/

namespace OMA.S_oeis_a080692

def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => min (|(i.1 : ℤ) - (j.1 : ℤ)|) ((i.1 : ℤ) + 1)

def a (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n + 1) * (M n).det

noncomputable def gamma : ℝ :=
  Filter.limUnder Filter.atTop
    (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) - Real.log (N : ℝ))

theorem main :
    Filter.Tendsto
      (fun n : ℕ =>
        (a n : ℝ) / ((2 : ℝ) ^ (n - 1) * ((1 / Real.sqrt 2) * (Real.log (n : ℝ) + gamma) - 1)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a080692
