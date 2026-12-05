import Mathlib

/-!
# An improved double-exponential lower bound for r_4(5,n)

Source: https://arxiv.org/abs/2605.04105
Credit: @max-otc

Claim: r_4(5,n) ≥ 2^(2^(Ω(n^(1/5)))), i.e. there is a constant c > 0 such that
r_4(5,n) ≥ 2^(2^(c * n^(1/5))) for all sufficiently large n.
Conventions: a 4-graph on N vertices is a finset of 4-element subsets of Fin N. r k s n is the least N
such that every k-graph on N vertices has a clique of size s or an independent set of size n.
Not stated here: the background Erdős–Hajnal conjecture and the earlier n^(1/7) bound.
-/

namespace OMA.S_arxiv_2605_04105

/-- The hypergraph Ramsey number r_k(s,n): the least N such that every k-uniform hypergraph on
`Fin N` contains a set of s vertices spanning all k-subsets as edges, or a set of n vertices
spanning no edge. -/
noncomputable def r (k s n : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ H : Finset (Finset (Fin N)), (∀ e ∈ H, e.card = k) →
    ((∃ S : Finset (Fin N), S.card = s ∧ ∀ e : Finset (Fin N), e ⊆ S → e.card = k → e ∈ H) ∨
     (∃ T : Finset (Fin N), T.card = n ∧ ∀ e : Finset (Fin N), e ⊆ T → e.card = k → e ∉ H))}

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ) ^ ((1 : ℝ) / 5))) ≤ (r 4 5 n : ℝ) := by
  sorry

end OMA.S_arxiv_2605_04105
