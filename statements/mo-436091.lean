import Mathlib

/-!
# Bound of a regular function that cancels at some points

Source: https://mathoverflow.net/questions/436091
Credit: @pankajarm

What is stated: the asker recalls the one-dimensional estimate (2): if a smooth f vanishes at k
points x_1, ..., x_k of a bounded convex set K, then the sup of |f| on K is at most
Diam(K)^k / k! times the sup on K of |f^(k)|, and asks whether an inequality like (2) holds in all
dimensions, maybe with some constraints on the points. The Lean statement says that in dimension
n at least 2 the answer is no for every configuration of k at least 2 points and with any constant
whatsoever: for every bounded convex K with nonempty interior in Euclidean n-space and every
choice of k points x_i of K, there is NO constant C such that every smooth f vanishing at all the
x_i satisfies |f y| <= C * M for all y in K whenever M bounds the norm of the k-th derivative of f
on K. So no constraint on the position of the points can rescue (2).
Reading choices: the size of the k-th derivative is the operator norm of the k-th Frechet derivative
`iteratedFDeriv ℝ k f` (the conclusion is insensitive to this choice, since the witness has k-th
derivative identically zero, so every k-th order partial derivative vanishes and the sum over
multi-indices in the asker's (3) is zero as well). The sup norm of the k-th derivative on K is
expressed by an arbitrary upper bound M. Smooth means `ContDiff ℝ ∞`, written with the coercion of
the top element of ℕ∞. K is assumed to have nonempty interior (the asker's own example uses a small
ball; for a K inside a line the problem is one-dimensional and (2) does hold). The constant C may
depend on n, k, K and the points. The case k = 1 is left out: there (2) is the mean value
inequality and is true.
Asks left out: positive results with a different number of derivatives or of points (for instance
bounds for unisolvent point sets in terms of lower-order derivatives) are not addressed.
How it is settled: refuted, in the proof file, by a product of k - 1 affine functions (the first
vanishing at two of the points, each other one at one further point): it vanishes at all k points,
its k-th derivative is identically zero, and it is nonzero somewhere in the interior of K.
-/

namespace OMA.S_mo_436091

theorem main : ∀ (n k : ℕ), 2 ≤ n → 2 ≤ k →
    ∀ (x : Fin k → EuclideanSpace ℝ (Fin n)) (K : Set (EuclideanSpace ℝ (Fin n))),
      Convex ℝ K → Bornology.IsBounded K → (interior K).Nonempty → (∀ i, x i ∈ K) →
      ¬ ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ i, f (x i) = 0) →
          ∀ M : ℝ, (∀ z ∈ K, ‖iteratedFDeriv ℝ k f z‖ ≤ M) → ∀ y ∈ K, |f y| ≤ C * M := by sorry

end OMA.S_mo_436091
