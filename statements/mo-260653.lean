import Mathlib

/-!
# Uniformly Random Independent Unit Vectors Inner Product Limit

Source: https://mathoverflow.net/questions/260653
Credit: @xor2k

The question text was taken from the dump copy of the post (dump of April 2024). The posing
sentences are:
  Suppose $V$ is a $N\times n$ matrix the columns of which are independently distributed
  uniformly on $\mathbf S^{N-1}$ the surface of the unit sphere in $\mathbf R^N$. I conjecture
  that $V^TV$ approaches the identity matrix in norm (say, norms that are equivalent to the
  Frobenius norm), as $N\to\infty$ in expectation or even almost surely. [...]
  Is the conjecture correct?
(The further requests, the joint distribution of V^T V and whether random matrix theory is
needed, are not precise claims and are not stated.)

What is stated: the positive claim of the conjecture in its in-expectation form: for every
fixed n, the expected Frobenius norm of V^T V - I tends to 0 as N tends to infinity, together
with the same statement for the expected squared Frobenius norm (convergence in mean square).

Reading choices:
* n is fixed and arbitrary (the asker needs the claim for arbitrarily given n); N runs over the
  natural numbers and only large N matter (for N = 0 the measure below is zero).
* The unit sphere S^{N-1} in R^N is `Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1`.
  The uniform distribution on it is the normalized surface measure: Mathlib's surface measure
  `(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere` (the cone measure, Lebesgue measure
  of the cones over a set times N) divided by its total mass. This is the rotation-invariant
  probability measure on the sphere; nothing else is substituted for it.
* Independent columns: the n columns form a point of (S^{N-1})^n with the product measure
  `Measure.pi` of n copies of the uniform measure; the matrix V has entries V a i = (v i) a.
* Norm: the Frobenius norm, written out as the square root of the sum of the squared entries.
  For fixed n all norms on n x n matrices are equivalent to it, so this covers the
  parenthetical 'norms that are equivalent to the Frobenius norm'.
* Convergence: 'in expectation' is read as convergence of the expected norm to 0. Both the
  first moment and the second moment of the norm are stated (a conjunction). The 'even almost
  surely' variant is not stated: the post gives no joint law of the matrices for different N
  (the answer on the page remarks the same), so it is not a precise claim.

Numeric check (Monte Carlo, normalized Gaussian samples, 200000 samples): the mean squared
Frobenius norm of V^T V - I is 1.4965 for (n, N) = (3, 4), 1.1992 for (4, 10), 0.3998 for
(5, 50), against n (n - 1) / N = 1.5, 1.2, 0.4.

Disclosure: answer 260905 on the page (not accepted) argues that the off-diagonal entries tend
to 0 almost surely via the strong law of large numbers for the Gaussian representation. The
answers on the page were not accepted, and answers after April 2024 were not available.
-/

namespace OMA.S_mo_260653

open MeasureTheory Metric Filter Topology Matrix

/-- The ambient space R^N. -/
abbrev E (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- The uniform distribution on the unit sphere S^{N-1} of R^N: the surface measure
normalized to total mass one. -/
noncomputable def unifSphere (N : ℕ) : Measure (sphere (0 : E N) 1) :=
  ((volume : Measure (E N)).toSphere Set.univ)⁻¹ • (volume : Measure (E N)).toSphere

/-- The N x n matrix whose i-th column is the unit vector v i. -/
def colMatrix {N n : ℕ} (v : Fin n → sphere (0 : E N) 1) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun a i => (v i : E N) a

/-- The Frobenius norm of a square matrix. -/
noncomputable def frob {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- For every fixed n, with V the N x n matrix of n independent uniform unit vectors in R^N,
the expectations of the Frobenius norm of V^T V - I and of its square tend to 0 as N tends to
infinity. -/
theorem main : ∀ n : ℕ,
    Tendsto (fun N : ℕ => ∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ∂
        Measure.pi (fun _ : Fin n => unifSphere N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ^ 2 ∂
        Measure.pi (fun _ : Fin n => unifSphere N)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_260653
