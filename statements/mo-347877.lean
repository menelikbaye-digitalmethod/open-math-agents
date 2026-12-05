import Mathlib

/-!
# Cut norm versus l_1 norm

Source: https://mathoverflow.net/questions/347877
Credit: @xor2k

The question (MathOverflow 347877) reads:
  Let K be the set of n x n matrices with zero diagonal entries and such that the sum of all
  entries is zero.
  The cut norm of a n x n matrix M is:
    cut(M) = sup_{S, T, S cap T = emptyset} | sum_{i in S, j in T} M_ij |
  How large can sum_{ij} |M_ij| be for a matrix M in K with cut norm 1?
  Is it possible to build explicit matrices attaining a high value?

The question fixes n and asks how large the l_1 norm sum_{ij} |M_ij| can be. What is stated: an
explicit family answering it from below, for the sizes n = 2 * 4^k: a matrix of K with cut norm
exactly 1 and l_1 norm at least 2^k, that is at least sqrt(n/2). Hence there is no bound
independent of n. An exact maximum for each n is not stated (the question gives no candidate).

Conventions:
* Matrices are real n x n matrices indexed by `Fin n`.
* The cut norm is the supremum of |sum_{i in S, j in T} M_ij| over all pairs of disjoint
  subsets S, T of the index set (empty sets allowed; they contribute 0), written `sSup`.
-/

namespace OMA.S_mo_347877

/-- The set K: zero diagonal and sum of all entries zero. -/
def InK {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, M i i = 0) ∧ ∑ i, ∑ j, M i j = 0

/-- The cut norm: the supremum of `|∑_{i ∈ S, j ∈ T} M i j|` over disjoint `S`, `T`. -/
noncomputable def cutNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r | ∃ S T : Finset (Fin n), Disjoint S T ∧ r = |∑ i ∈ S, ∑ j ∈ T, M i j|}

/-- For every `k`, a matrix of K of size `n = 2 * 4 ^ k` with cut norm 1 and l_1 norm at least
`2 ^ k = sqrt (n / 2)`. -/
theorem main : ∀ k : ℕ, ∃ M : Matrix (Fin (2 * 4 ^ k)) (Fin (2 * 4 ^ k)) ℝ,
    InK M ∧ cutNorm M = 1 ∧ (2 : ℝ) ^ k ≤ ∑ i, ∑ j, |M i j| := by
  sorry

end OMA.S_mo_347877
