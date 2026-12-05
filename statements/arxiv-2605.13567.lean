import Mathlib

/-!
# 4/9 is the smallest non-jump for 3-graphs (conjecture)

Source: https://arxiv.org/abs/2605.13567
Credit: @max-otc

Claim: 4/9 is a non-jump for 3-uniform hypergraphs (proved in the paper), and every
α with 0 ≤ α < 4/9 is a jump (the conjecture). The statement is the conjunction.
Convention: Frankl–Rödl jump definition. α is a jump if there is c > 0 such that for all
ε > 0 and t ≥ 3, every 3-graph on n ≥ n0 vertices with at least (α+ε)·C(n,3) edges has
a t-vertex subset spanning at least (α+c)·C(t,3) edges.
Not stated here: the link to Erdős's question.
-/

namespace OMA.S_arxiv_2605_13567

/-- α is a jump for 3-graphs (Frankl–Rödl definition). -/
def IsJump (α : ℝ) : Prop :=
  ∃ c : ℝ, c > 0 ∧ ∀ ε : ℝ, ε > 0 → ∀ t : ℕ, 3 ≤ t → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = 3) →
      (E.card : ℝ) ≥ (α + ε) * (n.choose 3 : ℝ) →
      ∃ S : Finset (Fin n), S.card = t ∧
        ((E.filter (fun e => e ⊆ S)).card : ℝ) ≥ (α + c) * (t.choose 3 : ℝ)

theorem main : ¬ IsJump (4/9) ∧ ∀ α : ℝ, 0 ≤ α → α < 4/9 → IsJump α := by
  sorry

end OMA.S_arxiv_2605_13567
