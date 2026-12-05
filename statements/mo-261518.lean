import Mathlib

/-!
# Are homotopy equivalent manifolds with homeomorpic boundaries themselves homeomorphic?

Source: https://mathoverflow.net/questions/261518 (Dean Barber, 6 February 2017)
Credit: @sobrien032

Question (MathOverflow 261518, Dean Barber, 2017). "Let $f:M \to M′$ be a homotopy equivalence of
topological manifolds with boundary such that $dim(M)=dim(M′)$ and $f:\partial M \to \partial M′$
is a homeomorphism. Does this imply the existence of a homeomorphism $\tilde{f}:M \to M′$?"

`main` states the affirmative answer.

Conventions:
* A topological `n`-manifold with boundary is formalized in the standard way as a Hausdorff,
  second-countable topological space equipped with a `ChartedSpace (EuclideanHalfSpace n)`
  structure, where `EuclideanHalfSpace n` is Mathlib's model half-space
  `{x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0}` (defined for `[NeZero n]`, i.e., `n ≥ 1`).
  For `n = 0`, every topological `0`-manifold is discrete with empty boundary and every homotopy
  equivalence between discrete spaces is a homeomorphism, so restricting to `n ≥ 1` omits only a
  trivial case where the claim holds and matches Mathlib's `EuclideanHalfSpace` API.
* Compactness and connectedness are not assumed, matching the question text.
* The manifold boundary `∂M` is Mathlib's `(modelWithCornersEuclideanHalfSpace n).boundary M`,
  consisting of points mapped to the frontier `{y | 0 = y 0}` of the half-space under charts.
* A homotopy equivalence `f : M → M'` is Mathlib's `ContinuousMap.HomotopyEquiv M M'`.
* The condition that `f : ∂M → ∂M'` is a homeomorphism is stated as the existence of a
  homeomorphism `h : ∂M ≃ₜ ∂M'` (with the subspace topologies) satisfying `(h x : M') = f (x : M)`
  for all `x : ∂M`, which simultaneously asserts that `f` maps `∂M` into `∂M'` and that its
  restriction is a homeomorphism.
* The open-ended follow-up ("If it is false, what are the obstructions and are there further
  conditions that make the statement true?") is not formalized because it asks for open-ended
  obstructions and sufficient conditions rather than a single precise mathematical proposition.
-/

namespace OMA.S_mo_261518

/-- If `f : M → M'` is a homotopy equivalence between topological `n`-manifolds with boundary that
restricts to a homeomorphism `∂M → ∂M'`, then `M` and `M'` are homeomorphic. -/
theorem main :
    ∀ (n : ℕ) [NeZero n]
      (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace n) M]
      (M' : Type*) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
      [ChartedSpace (EuclideanHalfSpace n) M']
      (f : ContinuousMap.HomotopyEquiv M M'),
      (∃ h : (modelWithCornersEuclideanHalfSpace n).boundary M ≃ₜ
          (modelWithCornersEuclideanHalfSpace n).boundary M',
        ∀ x : (modelWithCornersEuclideanHalfSpace n).boundary M, (h x : M') = f (x : M)) →
      Nonempty (M ≃ₜ M') := by
  sorry

end OMA.S_mo_261518
