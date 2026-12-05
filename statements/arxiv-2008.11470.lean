import Mathlib

/-!
# Integral representation of the complex sinc factor in the spectral kernel

Gernot Akemann, Zdzislaw Burda, and Mario Kieburg,
*Universality of local spectral statistics of products of random matrices*,
Equation (III.26).
https://arxiv.org/abs/2008.11470

The sine quotient in the local kernel is the average of a complex exponential
over the interval from minus one to one. The paper's argument
j − z₀ − i δt is written as an arbitrary complex number. The sine
quotient takes its removable value of one at zero.
-/

namespace OMA.S_arxiv_2008_11470

open scoped Interval

theorem main : ∀ (z : ℂ) ,
    (if z = 0 then 1 else Complex.sin ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z)) =
      (∫ r in (-1 : ℝ)..1, Complex.exp (Complex.I * (Real.pi : ℂ) * z * (r : ℂ))) / 2 := by
  sorry

end OMA.S_arxiv_2008_11470
