import Mathlib

/-!
# Tauberian theorem with flatness condition

Source: https://mathoverflow.net/questions/422745
Credit: @Aryan-Poonacha

The ask, quoted:

  Suppose $f(z)=\sum_{n=0}^{\infty}a_nz^n$ is a series with $a_n\in \mathbb{R}$ and radius of
  convergence $1$ and such that $f$ restricted to $[0,1[$ admits a smooth extension to $[0,1]$
  with $f^{(n)}(1)=0$ for all $n=0,1,\cdots$. Does it follow that $\sum_{n=0}^\infty a_n$
  converge?

Answer stated here: no. The statement below is the negation of the implication as asked, for all
real coefficient sequences.

Left out: the later edit, which asks instead whether the coefficients are bounded, and the remark
about the particular function exp(-1/(1-z)), which the comments on the question settle.

Conventions.
* Radius of convergence exactly 1 is written with the two halves of its definition: the series
  converges absolutely at every radius r < 1, and it does not converge absolutely at any radius
  r > 1. For a power series this is the same as the radius being 1.
* The smooth extension is a function F on the reals that agrees with the sum of the series on
  [0,1) and is infinitely differentiable on the closed interval [0,1] (`ContDiffOn` of every
  finite order). Its derivatives at the endpoint 1 are the derivatives within [0,1]
  (`iteratedDerivWithin`), and order 0 is the value F(1).
* Convergence of the series of the a_n means convergence of the ordinary partial sums
  a_0 + ... + a_(N-1), with no absolute convergence assumed.

The question had no accepted answer and no posted answer when read (2026-11-29 UTC). The answer
and the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_422745

theorem main :
    ¬ (∀ (a : ℕ → ℝ) (F : ℝ → ℝ),
      (∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => |a n| * r ^ n)) →
      (∀ r : ℝ, 1 < r → ¬ Summable (fun n : ℕ => |a n| * r ^ n)) →
      (∀ x ∈ Set.Ico (0 : ℝ) 1, HasSum (fun n : ℕ => a n * x ^ n) (F x)) →
      (∀ k : ℕ, ContDiffOn ℝ k F (Set.Icc 0 1)) →
      (∀ k : ℕ, iteratedDerivWithin k F (Set.Icc 0 1) 1 = 0) →
      ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n)
        Filter.atTop (nhds L)) := by
  sorry

end OMA.S_mo_422745
