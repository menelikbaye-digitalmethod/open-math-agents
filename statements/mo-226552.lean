import Mathlib

/-!
# convergence of unconstrained convex optimization

Source: https://mathoverflow.net/questions/226552
Credit: @faddat

Quoted from the question: Denote function `F(x) : R^n → R`, where `F(x)` is a smooth lower
bounded convex function (i.e. `F(x) > 0`). The hessian matrix of `F(x)` is positive definite.
However `F(x)` is not a strongly convex function, namely we can not assume the hessian matrix
`H(x) ≻ m I_n`. Suppose for the sequence `{x_k}`, the gradients of `F(x)` converge to zero:
`lim_{k → ∞} ‖g_k‖_2 = 0`, and `F(x_{k+1}) ≤ F(x_k)`, `k = 0, 1, ...`, where `g_k` is the
gradient of `F` at `x_k`. Do we have the following result:
`lim_{k → ∞} F(x_k) = inf_{x ∈ R^n} F(x)`?

Formalisation choices.
* `R^n` is `EuclideanSpace ℝ (Fin n)`, for an arbitrary dimension `n`.
* smooth means `ContDiff ℝ ∞ F` (infinitely differentiable), written without notation as
  `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F`.
* convex is `ConvexOn ℝ Set.univ F`; lower bounded is the stated `F(x) > 0` for all `x`.
* the Hessian at `v` is the second Fréchet derivative `fderiv ℝ (fderiv ℝ F) v`, a bilinear
  form; positive definite means it is positive on every pair `(w, w)` with `w ≠ 0`.
* the gradient `g_k` is the Riesz representative of `fderiv ℝ F (x k)`, so its Euclidean norm
  `‖g_k‖_2` equals the operator norm `‖fderiv ℝ F (x k)‖`, which is what is used.
* no strong convexity is assumed (the question stresses it is not available).
* the conclusion is that `F (x k)` converges to the infimum `⨅ v, F v` of `F` over `R^n`.
-/

namespace OMA.S_mo_226552

/-- For a smooth positive convex function on `R^n` with positive definite Hessian, any sequence
along which `F` is non-increasing and the gradient tends to zero has `F (x k) → inf F`. -/
theorem main : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F →
    ConvexOn ℝ Set.univ F →
    (∀ v, 0 < F v) →
    (∀ v w, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) v w w) →
    Filter.Tendsto (fun k => ‖fderiv ℝ F (x k)‖) Filter.atTop (nhds 0) →
    (∀ k, F (x (k + 1)) ≤ F (x k)) →
    Filter.Tendsto (fun k => F (x k)) Filter.atTop (nhds (⨅ v, F v)) := by
  sorry

end OMA.S_mo_226552
