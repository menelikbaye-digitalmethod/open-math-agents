import Mathlib

/-!
Sufficient conditions for positive semidefiniteness of a block matrix

Source: https://mathoverflow.net/questions/281165
Credit: @harryxo

The question asks when the positive semidefiniteness of the condensed matrix
of block gains and norms implies positive semidefiniteness of the original
symmetric matrix. The sufficient conditions here are positive semidefinite
diagonal blocks and bipartite support for the off-diagonal blocks.

Formalization notes
* A pair (i, a) indexes coordinate a within block row or column i, and all
  square blocks have the same dimension as in the question's simplification.
* For a diagonal block the gain is the infimum of the output norm over unit
  input vectors. For an off-diagonal block the coefficient is its Euclidean
  operator norm. These give the two norm ratios in the source by homogeneity.
* The bipartition is a Boolean coloring of block indices. An off-diagonal
  block with endpoints of the same color must be zero.
* The theorem gives a sufficient condition for the proposed test on the
  condensed matrix. A disproof would give a matrix satisfying the conditions
  on which that test fails.
-/

namespace OMA.S_mo_281165

open Matrix

def block {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  A.submatrix (fun a => (i, a)) (fun b => (j, b))

noncomputable def leastGain {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {r | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 ∧ r = ‖B.toEuclideanLin x‖}

noncomputable def condensed {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then leastGain (block A i i)
    else ‖(block A i j).toEuclideanLin.toContinuousLinearMap‖

theorem main :
    ∀ (n d : ℕ) (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (side : Fin n → Bool),
      A.IsHermitian →
      (∀ i, (block A i i).PosSemidef) →
      (∀ i j, i ≠ j → side i = side j → block A i j = 0) →
      (condensed A).PosSemidef → A.PosSemidef := by
  sorry

end OMA.S_mo_281165
