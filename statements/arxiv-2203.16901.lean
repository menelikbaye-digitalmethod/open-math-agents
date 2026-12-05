import Mathlib

/-!
# Lower bound on the domination number of hypercubes for n a multiple of 6

Source: https://arxiv.org/abs/2203.16901
Credit: @max-otc

Claim: for n a positive multiple of 6, γ(Q_n) ≥ (n-2)·2^n / (n^2-2n-2).
Conventions: Q_n has vertex set Fin n → Bool, with adjacency given by flipping exactly one coordinate.
A dominating set is a finset S such that every vertex is in S or adjacent to a member of S.
γ(Q_n) is the least cardinality of a dominating set. The inequality is stated in ℝ.
Not stated here: the open problem of determining γ(Q_n) for n ≥ 10, and the earlier bound 2^n/n.
-/

namespace OMA.S_arxiv_2203_16901

/-- `S` dominates the n-cube: every vertex is in `S` or differs from a member of `S` in exactly one coordinate. -/
def IsDominating (n : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ v : Fin n → Bool, v ∈ S ∨ ∃ i : Fin n, Function.update v i (!v i) ∈ S

/-- The domination number of the n-dimensional hypercube. -/
noncomputable def domNum (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n → Bool), S.card = k ∧ IsDominating n S}

theorem main : ∀ n : ℕ, 0 < n → 6 ∣ n →
    ((n : ℝ) - 2) * 2 ^ n / ((n : ℝ) ^ 2 - 2 * n - 2) ≤ (domNum n : ℝ) := by
  sorry

end OMA.S_arxiv_2203_16901
