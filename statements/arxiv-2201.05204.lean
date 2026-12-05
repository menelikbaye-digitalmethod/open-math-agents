import Mathlib

/-!
# Sign disagreement under a uniform dither is the distance up to a truncation error

Source: https://arxiv.org/abs/2201.05204, Lemma 2.2 (Sjoerd Dirksen, Shahar Mendelson and
Alexander Stollenwerk, "Sharp estimates on random hyperplane tessellations")

Fix lam > 0 and let tau be uniformly distributed on the interval [-lam, lam]. Put
phi_lam(x) = |x| - lam if |x| ≥ lam and phi_lam(x) = 0 otherwise. Then for all real a and b the
probability p that a + tau and b + tau have different signs satisfies
|2 lam p - |a - b|| ≤ phi_lam(a) + phi_lam(b).

Modelling notes. The sign takes the values 1 and -1, with sign 1 at zero; this is the convention
of the paper's proof (Appendix A), where the signs of a + tau and b + tau differ exactly when
a < -tau ≤ b for a < b. The uniform distribution on [-lam, lam] is Lebesgue measure conditioned
on that interval, `ProbabilityTheory.cond volume (Set.Icc (-lam) lam)`, that is, Lebesgue measure
restricted to the interval and divided by its length 2 lam. This is a lemma proved in the paper;
the paper's main theorems and its open question on the range of lam are not what is stated here.
-/

namespace OMA.S_arxiv_2201_05204

open MeasureTheory

/-- The sign function with values in {1, -1}, equal to 1 at zero. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The truncation error phi_lam(x) = (|x| - lam) 1_{|x| ≥ lam}. -/
noncomputable def phi (lam x : ℝ) : ℝ := if lam ≤ |x| then |x| - lam else 0

theorem main : ∀ lam : ℝ, 0 < lam → ∀ a b : ℝ,
    abs (2 * lam * (ProbabilityTheory.cond volume (Set.Icc (-lam) lam)
        {t : ℝ | sgn (a + t) ≠ sgn (b + t)}).toReal - |a - b|) ≤ phi lam a + phi lam b := by
  sorry

end OMA.S_arxiv_2201_05204
