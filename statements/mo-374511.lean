import Mathlib

/-!
# Two questions on asymptotic expansion of confluent hypergeometric functions for real variable $x, |x| \to \infty$

Source: https://mathoverflow.net/questions/374511
Credit: @pankajarm

What is stated: the asker asks whether the limiting form
M(a;b;z) ~ e^z z^(a-b) Gamma(b)/Gamma(a) (meaning that the quotient tends to 1) is correct
as |z| tends to infinity, in particular for real z = x with |x| tending to infinity.
The answer is no as stated: the formula is a statement about x tending to plus infinity only.
For the Kummer function with a = 1, b = 2 (so M(1;2;x) = (e^x - 1)/x) the Lean statement says,
for the quotient q(x) = M(1;2;x) / (e^x x^(1-2) Gamma(2)/Gamma(1)):
(i) q(x) tends to 1 as x tends to plus infinity;
(ii) q(x) tends to minus infinity as x tends to minus infinity;
(iii) hence q(x) does not tend to 1 as |x| tends to infinity (cocompact filter of the reals).
Reading choices: M(a;b;x) is the Kummer series, the sum over n of (a)_n/(b)_n x^n/n!, with the
rising factorial (a)_n written as the product of a + i over i < n. The parameters a = 1, b = 2
are chosen so that the exponent a - b = -1 is an integer and the real power x^(a-b) is
unambiguous for negative x (Mathlib gives x^(-1) = 1/x for every real x). The relation ~ is read
as the asker defines it: the quotient tends to 1.
Asks left out: the proof of the limiting form at plus infinity for general a, b, the complex
sectors in which it holds, uniformity in the parameters, and the request for references.
How it is settled: proved; the series for a = 1, b = 2 sums to (e^x - 1)/x, so the quotient
equals 1 - e^(-x) for x nonzero, which tends to 1 at plus infinity and to minus infinity at
minus infinity.
-/

namespace OMA.S_mo_374511

open Filter Topology

/-- Kummer's confluent hypergeometric function `M(a;b;x) = ∑ (a)_n / (b)_n * x^n / n!`. -/
noncomputable def M (a b x : ℝ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.range n, (a + (i : ℝ))) / (∏ i ∈ Finset.range n, (b + (i : ℝ)))
    * x ^ n / (n.factorial : ℝ)

theorem main :
    Tendsto (fun x : ℝ => M 1 2 x /
        (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => M 1 2 x /
        (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) atBot atBot ∧
    ¬ Tendsto (fun x : ℝ => M 1 2 x /
        (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) (cocompact ℝ) (𝓝 1) := by sorry

end OMA.S_mo_374511
