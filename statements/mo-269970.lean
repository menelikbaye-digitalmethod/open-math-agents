import Mathlib

/-!
# homotopy type of metric spheres

Source: https://mathoverflow.net/questions/269970
Credit: @pankajarm

What is stated: the answer to the first question is no, for every dimension n at least 2 and every
epsilon > 0. There is a metric d on the set X = R^n such that the identity map F from (X,d) to
Euclidean R^n satisfies (1+eps)^(-1) d(x,y) <= |F(x)-F(y)| <= (1+eps) d(x,y) for all x, y (here
U_p is all of X and p = 0, F(p) = 0), and yet for every r0 > 0 there is a radius 0 < r < r0 for
which the image F(S_r(p)) of the metric sphere S_r(p) = {x : d(x,p) = r}, with the topology it has
as a subset of R^n, is not homotopy equivalent to the Euclidean sphere of radius (1+eps) r about
F(p), nor to the one of radius (1+eps)^(-1) r. So the homotopy equivalence does not hold for all
sufficiently small r.
Reading choices: R^n is EuclideanSpace R (Fin n). The metric space (X,d) is given by a distance
function d on R^n together with the four metric axioms, listed explicitly. F is the identity, so
F(S_r(p)) is the subset {x | d x 0 = r} of Euclidean space with the subspace topology (F is a
homeomorphism because it is bi-Lipschitz). Homotopy equivalent means there is a
ContinuousMap.HomotopyEquiv. Sufficiently small r is negated as: arbitrarily small bad radii exist.
The case n = 1 is not treated (n >= 2, so the Euclidean spheres are connected).
Asks left out: whether the homotopy can be made proper (moot), and the variant for Alexandrov
spaces with curvature bounded below at a regular point.
How it is settled: refuted in the proof file with d(x,y) = max(|x-y|, |psi(|x|) - psi(|y|)|),
psi(s) = (1+eps) dist(s, {0} union {q^k}), q = eps/(4+2 eps); for suitable small r the set
{d(x,0) = r} contains points of two different norms that no path inside the set can join.
-/

namespace OMA.S_mo_269970

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, (1 + ε)⁻¹ * d x y ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (1 + ε) * d x y) ∧
      ∀ r₀ : ℝ, 0 < r₀ → ∃ r : ℝ, 0 < r ∧ r < r₀ ∧
        IsEmpty (ContinuousMap.HomotopyEquiv {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ((1 + ε) * r))) ∧
        IsEmpty (ContinuousMap.HomotopyEquiv {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ((1 + ε)⁻¹ * r))) := by sorry

end OMA.S_mo_269970
