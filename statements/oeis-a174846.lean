import Mathlib

/-!
# OEIS A174846: e.g.f. AGM(1, exp(4x)), growth rate of coefficients

Source: https://oeis.org/A174846

Credit: @max-otc

Claim: the limit r = lim |a(n)/n!|^(-1/n) exists and is finite, with r < 0.8, where a(n) = n! [x^n] AGM(1, exp(4x)).
Conventions: offset 0. AGM is the real Gauss arithmetic-geometric mean for positive arguments, defined as the supremum of the geometric-mean sequence b_k (k ≥ 1) of the iteration (a,b) -> ((a+b)/2, sqrt(ab)), which increases to the AGM. a(n) is the n-th derivative at 0 of x -> AGM(1, exp(4x)).
Not stated here: the later comment r = Pi/4 (Kotesovec) and the radius-of-convergence question.
-/

namespace OMA.S_oeis_a174846

/-- One step of the Gauss AGM iteration. -/
noncomputable def agmStep (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- Arithmetic-geometric mean of Gauss for positive reals: the geometric-mean sequence from step 1 on is increasing and bounded, with the AGM as its supremum. -/
noncomputable def agm (x y : ℝ) : ℝ :=
  ⨆ k : ℕ, (agmStep^[k + 1] (x, y)).2

/-- a(n) = n-th derivative at 0 of AGM(1, exp(4x)), i.e. n! times the e.g.f. coefficient. -/
noncomputable def a (n : ℕ) : ℝ :=
  iteratedDeriv n (fun x : ℝ => agm 1 (Real.exp (4 * x))) 0

theorem main : ∃ r : ℝ,
    Filter.Tendsto (fun n : ℕ => (|a n / (n.factorial : ℝ)|) ^ (-(1 / (n : ℝ))))
      Filter.atTop (nhds r) ∧ r < 4 / 5 := by
  sorry

end OMA.S_oeis_a174846
