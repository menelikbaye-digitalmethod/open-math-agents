import Mathlib

/-!
# Trace class operators convergent series

Source: https://mathoverflow.net/questions/261999 (Kinzlin, 11 February 2017)
Credit: @sobrien032

Question (MathOverflow 261999). Given an orthonormal basis, the post considers the matrix
expansion of a compact operator and asks:

"This made me wonder whether the result is still true if $K$ is a trace-class operator and the convergence is assumed to be in trace-norm as well? Does anybody know this?"

`main` states that the square matrix partial sums of each trace-class operator converge to it
in trace norm for the given orthonormal basis.

* The Hilbert space is complete and has a given Hilbert basis indexed by the natural numbers,
  as in the displayed series. This entails separability. The scalar field can be real or complex
  through `RCLike`.
* The coefficient is `inner 𝕜 (e n) (K (e m))`. Mathlib's `rankOne 𝕜 (e n) (e m)` sends
  `x` to `inner 𝕜 (e m) x • e n` using the inner product linear in the second argument.
* Trace norm is expressed in its standard nuclear norm form for Hilbert spaces. It is the
  infimum of the sums of `‖u j‖ * ‖v j‖` over absolutely summable rank-one decompositions of
  the operator. The infimum is taken in the extended nonnegative reals, and trace class
  means this value is finite. The decomposition uses operator-norm summation.
  The singular-vector expansion gives the upper bound by the sum of singular values.
  Testing a decomposition on finite families of left and right singular vectors and applying
  Bessel's inequality gives the reverse bound.
* Kinzlin confirmed the square limiting process in the comments. Each cutoff includes both
  indices from zero through `N`, so both sums use `Finset.range (N + 1)`.
* The compact-operator expansion is background for the question. The request for a person who
  knows the result and the link to Wikipedia supply context and do not add mathematical claims.
-/

namespace OMA.S_mo_261999

open scoped BigOperators ENNReal Topology

/-- The extended trace norm of a Hilbert-space operator, in nuclear norm form. -/
noncomputable def traceNorm {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (K : H →L[𝕜] H) : ℝ≥0∞ :=
  sInf {r | ∃ u v : ℕ → H,
    Summable (fun j => ‖u j‖ * ‖v j‖) ∧
    HasSum (fun j => InnerProductSpace.rankOne 𝕜 (u j) (v j)) K ∧
    r = ENNReal.ofReal (∑' j, ‖u j‖ * ‖v j‖)}

/-- The matrix units with both indices at most `N`, weighted by the matrix entries of `K`. -/
noncomputable def matrixPartialSum {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (e : HilbertBasis ℕ 𝕜 H) (K : H →L[𝕜] H) (N : ℕ) :
    H →L[𝕜] H :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
    inner 𝕜 (e n) (K (e m)) • InnerProductSpace.rankOne 𝕜 (e n) (e m)

/-- Every trace-class operator is the trace-norm limit of its square matrix partial sums. -/
theorem main : ∀ (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : HilbertBasis ℕ 𝕜 H)
    (K : H →L[𝕜] H), traceNorm K < ⊤ →
    Filter.Tendsto (fun N => traceNorm (K - matrixPartialSum e K N)) Filter.atTop (𝓝 0) := by
  sorry

end OMA.S_mo_261999
