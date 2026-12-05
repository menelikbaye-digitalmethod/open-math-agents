import Mathlib

namespace OMA.S_arxiv_2408_09589

open scoped BigOperators

/-- Nonnegative weights whose sum on the edges through each vertex is one. -/
def FractionalPerfect {n : ℕ} (E : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ w e) ∧ ∀ v : Fin n, (∑ e ∈ E, if v ∈ e then w e else 0) = 1

noncomputable def entropy {n : ℕ} (E : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) : ℝ :=
  ∑ e ∈ E, -(w e * Real.log (w e))

/-- The supremal entropy of a fractional perfect matching of the hypergraph. -/
noncomputable def hypergraphEntropy {n : ℕ} (E : Finset (Finset (Fin n))) : ℝ :=
  sSup (Set.range fun w : {w // FractionalPerfect E w} => entropy E w.1)

/--
Matthew Kwan, Roodabeh Safavi, and Yiting Wang,
*Counting Perfect Matchings in Dirac Hypergraphs*, arXiv:2408.09589v2,
Proposition 3.4 (https://arxiv.org/abs/2408.09589).

The entropy of a C-well-distributed fractional perfect matching in a
k-uniform hypergraph on n vertices is within (2 log C / k) n of the
maximum fractional perfect matching entropy.
-/
theorem main : ∀ (n k : ℕ), 0 < n → 2 ≤ k →
    ∀ (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = k) →
    ∀ (w : Finset (Fin n) → ℝ), FractionalPerfect E w →
    ∀ C : ℝ, 0 < C →
      (∀ e ∈ E, (C * (n : ℝ) ^ (k - 1))⁻¹ ≤ w e ∧ w e ≤ C / (n : ℝ) ^ (k - 1)) →
      hypergraphEntropy E - entropy E w ≤ (2 * Real.log C / k) * n := by sorry

end OMA.S_arxiv_2408_09589
