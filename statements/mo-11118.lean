import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Growth of the k-clique probability in the uniform random graph G(n, M)

For fixed k ≥ 3 and 1 < c < 2, let t_k(n, M) be the probability that a uniformly random
simple graph on n vertices with M edges contains a k-clique. Is it true that
t_k(n, M + 1) - t_k(n, M) ≥ n^(-d) for some constant d (depending on k and c) whenever
n is sufficiently large and k(k+1)/2 ≤ M ≤ n^c?

Source: https://mathoverflow.net/questions/11118
-/

namespace OMA.S_mo_11118

/-- The finset of all edge sets of simple graphs on Fin n with exactly M edges. -/
def graphsWithEdges (n M : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  ((Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag)).powersetCard M

/-- Whether an edge set E on Fin n contains a k-clique. -/
def HasClique {n : ℕ} (k : ℕ) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ E

/-- The probability t_k(n, M) that G(n, M) contains a k-clique. -/
noncomputable def cliqueProb (n k M : ℕ) : ℝ := by
  classical
  exact (((graphsWithEdges n M).filter (HasClique k)).card : ℝ) /
    ((graphsWithEdges n M).card : ℝ)

/-- Polynomial lower bound on the increment t_k(n, M + 1) - t_k(n, M) for k(k+1)/2 ≤ M ≤ n^c. -/
theorem main :
    ∀ (k : ℕ), 3 ≤ k → ∀ (c : ℝ), 1 < c → c < 2 →
      ∃ (d n₀ : ℕ), ∀ (n M : ℕ), n₀ ≤ n → k * (k + 1) / 2 ≤ M → (M : ℝ) ≤ (n : ℝ) ^ c →
        cliqueProb n k (M + 1) - cliqueProb n k M ≥ 1 / ((n : ℝ) ^ d) := by
  sorry

end OMA.S_mo_11118
