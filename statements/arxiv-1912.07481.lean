import Mathlib

/-!
# Zero-chain property and approximate dual solution for a bilinear saddle point instance

Source: https://arxiv.org/abs/1912.07481, Proposition 3.1 and Lemma 3.3 (Junyu Zhang, Mingyi Hong
and Shuzhong Zhang, "On Lower Iteration Complexity Bounds for the Saddle Point Problems")

The worst-case instance of the paper uses the n x n coupling matrix A of display (13): ones on the
anti-diagonal and minus ones just below it, so that A is symmetric and A^2 is tridiagonal with
diagonal (1, 2, ..., 2) and off-diagonal entries -1.

* Proposition 3.1 (zero-chain property): if 1 ≤ k ≤ n - 1 and v lies in the span of the first k
  unit vectors, then A^2 v lies in the span of the first k + 1 unit vectors.
* Lemma 3.3 (approximate optimal solution): let α > 0 and let q be the smallest root of
  1 - (2 + α) q + q^2 = 0, which lies in (0, 1). With the paper's choice of b, the optimality
  condition of the dual problem is the linear system (A^2 + α I) y = e_1, which has a unique solution
  y*. The geometric vector with entries q^i / (1 - q), i = 1, ..., n, satisfies
  ‖ŷ - y*‖ ≤ q^(n+1) / (α (1 - q)) in the Euclidean norm.

Modelling notes. Indices are 0-based, so the paper's entry (i, j) is `A n ⟨i - 1, _⟩ ⟨j - 1, _⟩` and
the paper's ŷ_i is `yhat n α ⟨i - 1, _⟩`. In the paper α = 4 μ_x μ_y / L_xy^2 for positive problem
parameters; every α > 0 arises this way, so α is taken as the parameter, and the system
(A^2 + α I) y = e_1 is the form to which the proof of Lemma 3.3 reduces the optimality condition
of the dual function. The Euclidean norm is written out as the square root of the sum of squares.
Only these two auxiliary results are stated here, not the paper's lower complexity bounds and not
the open question about matching upper bounds.
-/

namespace OMA.S_arxiv_1912_07481

open Matrix

/-- The coupling matrix of display (13): entry 1 on the anti-diagonal and -1 directly below it
(0-based: 1 where i + j = n - 1 and -1 where i + j = n). -/
def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val + j.val + 1 = n then 1 else if i.val + j.val = n then -1 else 0

/-- The root q = ((2 + α) - sqrt ((2 + α)^2 - 4)) / 2 of 1 - (2 + α) q + q^2 = 0. -/
noncomputable def q (α : ℝ) : ℝ := ((2 + α) - Real.sqrt ((2 + α) ^ 2 - 4)) / 2

/-- The approximate solution (17): the paper's i-th entry is q^i / (1 - q), for i = 1, ..., n. -/
noncomputable def yhat (n : ℕ) (α : ℝ) : Fin n → ℝ :=
  fun i => q α ^ (i.val + 1) / (1 - q α)

/-- The first unit vector e_1. -/
def e1 (n : ℕ) : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0

theorem main :
    (∀ (n k : ℕ) (v : Fin n → ℝ), 1 ≤ k → k + 1 ≤ n →
      (∀ i : Fin n, k ≤ i.val → v i = 0) →
      ∀ i : Fin n, k + 1 ≤ i.val → ((A n ^ 2) *ᵥ v) i = 0) ∧
    (∀ (n : ℕ) (α : ℝ), 0 < n → 0 < α →
      (0 < q α ∧ q α < 1 ∧ 1 - (2 + α) * q α + q α ^ 2 = 0 ∧
        ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t) ∧
      ∃ y : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y = e1 n ∧
        (∀ z : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = e1 n → z = y) ∧
        Real.sqrt (∑ i, (yhat n α i - y i) ^ 2) ≤ q α ^ (n + 1) / (α * (1 - q α))) := by
  sorry

end OMA.S_arxiv_1912_07481
