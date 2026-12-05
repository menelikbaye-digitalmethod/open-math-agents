import Mathlib

/-!
# Generalized Stone Weierstrass theorem: polynomial approximation with all derivatives

Source: https://mathoverflow.net/questions/85153
Credit: @xor2k

The post: 'Given a smooth function f on some compact K in the euclidean space R^d, does exist a
sequence of polynomial functions p_n such that p_n and all of its derivatives converge uniformly
to f in K.' and 'I just clarify that the convergence is in the sens that the derivatives of p_n
converge uniformly to the corresponding ones of f in K.'

`main` is the positive claim as asked (the answer is yes).

Reading choices.
* The euclidean space R^d is `EuclideanSpace ℝ (Fin d)`, for every `d : ℕ` (also `d = 0`).
* 'A smooth function f on some compact K': `K` is an arbitrary compact set, and `f` is a real
  function that is smooth (infinitely differentiable, `ContDiffOn ℝ ∞`) on some open set `U`
  containing `K`. This is the usual meaning of smooth on a compact set, on which derivatives
  make sense at every point of `K`; it contains the case of a function smooth on the whole
  space (`U = Set.univ`). Outside `U` the function `f` is arbitrary. A reading in which `f` is
  given only on `K` (for example in the sense of Whitney jets) is not what is stated here.
* A polynomial function is the evaluation of a polynomial `p n : MvPolynomial (Fin d) ℝ` in the
  coordinates of the point (`y.ofLp i` is the `i`-th coordinate of `y`).
* 'p_n and all of its derivatives converge uniformly to the corresponding ones of f in K': for
  every order `k` (order `0` is the function itself) the `k`-th Frechet derivative
  `iteratedFDeriv ℝ k` of `p n`, a continuous multilinear map that contains all partial
  derivatives of order `k`, converges to that of `f` uniformly on `K` in the operator norm
  (`TendstoUniformlyOn`). In finite dimension this is the same as uniform convergence on `K` of
  every partial derivative of every order. One sequence works for all orders at once.

Disclosure: the offline dump used as source (it ends in April 2024) records no answer to this
question; there was no accepted answer, and later answers were not available. The claim is a
classical fact (polynomials are dense in the space of smooth functions with its usual topology,
for instance by convolution with polynomial kernels); the post asks whether it holds and does
not quote it.
-/

namespace OMA.S_mo_85153

open scoped ContDiff

/-- Polynomial approximation of a smooth function on a compact set, together with all
derivatives. -/
theorem main :
    ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (U K : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U → ContDiffOn ℝ ∞ f U → IsCompact K → K ⊆ U →
      ∃ p : ℕ → MvPolynomial (Fin d) ℝ, ∀ k : ℕ,
        TendstoUniformlyOn
          (fun n x => iteratedFDeriv ℝ k (fun y => MvPolynomial.eval y.ofLp (p n)) x)
          (iteratedFDeriv ℝ k f) Filter.atTop K := by
  sorry

end OMA.S_mo_85153
