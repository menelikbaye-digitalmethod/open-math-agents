import Mathlib

/-!
# Hitting probabilities of the steady state cluster growth process: solving the jump recursion

Source: https://arxiv.org/abs/1809.03462, Lemma 7 (Edward Crane, "Steady state clusters and the
Rath-Toth mean field forest fire model")

In the paper, w_k = (2 / k) C(2k - 2, k - 1) 4^(-k) is the size distribution of the steady state
cluster (Lemma 2), and p_r is the probability that the size of the growing cluster C_1 takes the
value r before its explosion time. Lemma 7 says that p_r = C(2r - 2, r - 1) 4^(1 - r) for every
r ≥ 1.

Modelling note: the cluster growth process itself is not formalized here. The proof of Lemma 7
begins by observing that p_1 = 1 and that, since the size reaches r by a jump from r - k for exactly
one k, p_r = ∑_{k=1}^{r-1} p_{r-k} w_k for r ≥ 2; the closed formula is then deduced from this
recursion alone. What is stated below is that deduction: every real sequence satisfying
p_1 = 1 and the recursion is given by the closed formula of Lemma 7. The value p 0 plays no role.
-/

namespace OMA.S_arxiv_1809_03462

/-- The weights w_k = (2 / k) C(2k - 2, k - 1) 4^(-k) of Lemma 2 of the paper. -/
noncomputable def w (k : ℕ) : ℝ := 2 / (k : ℝ) * ((2 * k - 2).choose (k - 1) : ℝ) / 4 ^ k

theorem main : ∀ p : ℕ → ℝ, p 1 = 1 →
    (∀ r : ℕ, 2 ≤ r → p r = ∑ k ∈ Finset.Icc 1 (r - 1), p (r - k) * w k) →
    ∀ r : ℕ, 1 ≤ r → p r = ((2 * r - 2).choose (r - 1) : ℝ) / 4 ^ (r - 1) := by
  sorry

end OMA.S_arxiv_1809_03462
