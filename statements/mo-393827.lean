import Mathlib

/-!
# Do higher-order splines with Lipschitz derivatives exist on finite sets?

Source: https://mathoverflow.net/questions/393827
Credit: @xor2k

The question (MathOverflow 393827) reads:
  Fix k in N^+ and let E=(e_i,f_i)_{i=1}^I a subset of R^n x R^m be a non-empty finite set with
  e_i != e_j whenever i != j.
  [...]
  In general (ie, for n,m potentially not equal to 1) does there exist a function
  f in C^{k,1}(R^n,R^m) satisfying:
  f(e_i)=f_i for all i=1,...,I ?
  If not, are there mild conditions under which this type of interpolator must exist?

What is stated: the answer YES to the first question, for every k >= 1, all dimensions n and m,
every number I >= 1 of data points with pairwise distinct nodes e_i and arbitrary values f_i.
The second question is conditional on a negative answer and is not stated. The case n = m = 1
with the Lagrange polynomial, which the asker already knows, is not stated either.

Conventions and reading choices:
* R^n and R^m are `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with the Euclidean
  norm (all norms on these spaces are equivalent, so the class below does not depend on it).
* The data set is given as nodes `e : Fin I → R^n`, injective (e_i != e_j for i != j), and
  values `y : Fin I → R^m` (the f_i of the post, renamed so as not to clash with the function f).
* C^{k,1}(R^n,R^m) is read in its usual sense: f is k times continuously differentiable
  (`ContDiff ℝ k f`) and its k-th derivative, the map x to the k-linear map D^k f(x) with the
  operator norm (`iteratedFDeriv ℝ k f`), is Lipschitz on all of R^n with some constant K.
  This global reading is the stronger one; it implies the local reading (Lipschitz on compact
  sets) and the interpolant found is even smooth with compact support.
* Interpolation means f(e_i) = f_i for every i, as in the post.
-/

namespace OMA.S_mo_393827

/-- For every `k ≥ 1`, all `n`, `m` and every non-empty finite family of data points with
pairwise distinct nodes, there is a `C^{k,1}` map from `R^n` to `R^m` interpolating them. -/
theorem main :
    ∀ (k : ℕ), 1 ≤ k → ∀ (n m I : ℕ), 1 ≤ I → ∀ (e : Fin I → EuclideanSpace ℝ (Fin n))
      (y : Fin I → EuclideanSpace ℝ (Fin m)), Function.Injective e →
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        ContDiff ℝ k f ∧ (∃ K, LipschitzWith K (iteratedFDeriv ℝ k f)) ∧
        ∀ i, f (e i) = y i := by
  sorry

end OMA.S_mo_393827
