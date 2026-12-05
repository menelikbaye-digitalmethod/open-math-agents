import Mathlib

/-!
# The weight criterion for a quasi-stable clique configuration

Henri Derycke, Mark Dukes, and Yvan Le Borgne,
*The sandpile model on the complete split graph: q,t-Schröder polynomials,
sawtooth polyominoes, and a cycle lemma*, Proposition 5.7(b).
https://arxiv.org/abs/2402.15372

The clique of the complete split graph has n non-sink vertices, and
the independent part has d vertices. Compactness bounds the difference
between any two clique heights by n + d + 1. The sum of the Euclidean
quotients of those heights by n + d + 1 vanishes exactly when every
height is nonnegative and at most n + d.
-/

namespace OMA.S_arxiv_2402_15372

def cliqueWeight (n d : ℕ) (u : Fin n → ℤ) : ℤ :=
  ∑ i, u i / ((n : ℤ) + d + 1)

theorem main : ∀ (n d : ℕ), 1 ≤ n → ∀ (u : Fin n → ℤ), Antitone u →
    (∀ i j, u i - u j ≤ (n : ℤ) + d + 1) →
    ((∀ i, 0 ≤ u i ∧ u i ≤ (n : ℤ) + d) ↔ cliqueWeight n d u = 0) := by
  sorry

end OMA.S_arxiv_2402_15372
