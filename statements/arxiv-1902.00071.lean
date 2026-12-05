import Mathlib

/-!
# The simple upper bound on the expected smoothness constant for b-nice sampling

Source: https://arxiv.org/abs/1902.00071, Theorem 2 with Proposition 1 (Nidham Gazagnadou,
Robert M. Gower and Joseph Salmon, "Optimal mini-batch and step sizes for SAGA")

There are n data points with smoothness constants L_1, ..., L_n, with average Lbar and maximum
Lmax, and every batch B of points has a smoothness constant L_B. Under b-nice sampling (a batch of
size b drawn uniformly at random), Proposition 1 of the paper gives the expected smoothness
constant as the maximum over the points i of the sum of L_B over all batches B of size b that
contain i, divided by the binomial coefficient C(n - 1, b - 1). Theorem 2 bounds it by

  L_simple(b) = (n / b) ((b - 1) / (n - 1)) Lbar + (1 / b) ((n - b) / (n - 1)) Lmax,

which interpolates between Lmax at b = 1 and Lbar at b = n.

Modelling notes. The expected smoothness constant is taken to be the closed formula of
Proposition 1, so no gradients or expectations appear. The batch constants L_B are an arbitrary
function of the batch subject to the one property of them that the paper's proof of Theorem 2 uses:
L_B is at most the average of the L_j over j in B, for every batch of size b (in the paper this
follows from subadditivity of the largest eigenvalue). The paper has n - 1 in a denominator, so
n is at least 2 here. Nonnegativity of the L_j is not needed. The paper's other bounds (the
Bernstein bound, the practical estimate) and its optimal mini-batch size are not stated here.
-/

namespace OMA.S_arxiv_1902_00071

/-- The expected smoothness constant of b-nice sampling on n points, by the formula of
Proposition 1: the maximum over the points i of the sum of the batch constants `LB B` over all
batches B of size b containing i, divided by C(n - 1, b - 1). -/
noncomputable def expectedSmoothness (n b : ℕ) (LB : Finset (Fin n) → ℝ) : ℝ :=
  (1 / ((n - 1).choose (b - 1) : ℝ)) *
    ⨆ i : Fin n, ∑ B ∈ (Finset.univ.powersetCard b).filter (fun B => i ∈ B), LB B

/-- The simple bound L_simple(b) of Theorem 2, built from the average and the maximum of the
individual smoothness constants `L i`. -/
noncomputable def simpleBound (n b : ℕ) (L : Fin n → ℝ) : ℝ :=
  ((n : ℝ) / (b : ℝ)) * (((b : ℝ) - 1) / ((n : ℝ) - 1)) * ((1 / (n : ℝ)) * ∑ i, L i) +
    (1 / (b : ℝ)) * (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) * ⨆ i : Fin n, L i

theorem main : ∀ (n b : ℕ), 2 ≤ n → 1 ≤ b → b ≤ n → ∀ (L : Fin n → ℝ)
    (LB : Finset (Fin n) → ℝ),
    (∀ B : Finset (Fin n), B.card = b → LB B ≤ (1 / (b : ℝ)) * ∑ j ∈ B, L j) →
    expectedSmoothness n b LB ≤ simpleBound n b L := by
  sorry

end OMA.S_arxiv_1902_00071
