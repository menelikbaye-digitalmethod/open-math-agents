import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2009_11077

/-- The geometric realization of the independence complex on the induced vertex set U. -/
abbrev IndependenceRealization {n : ℕ} (G : SimpleGraph (Fin n)) (U : Set (Fin n)) :=
  {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, i ∉ U → p i = 0) ∧ ∀ i j, G.Adj i j → p i = 0 ∨ p j = 0}

abbrev SphereIn (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- An induced cycle of length a positive multiple of three. -/
def HasForbiddenCycle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ v : Fin (3 * k) ↪ Fin n, ∀ i j,
    G.Adj (v i) (v j) ↔ (i.val + 1) % (3 * k) = j.val ∨ (j.val + 1) % (3 * k) = i.val

/-- Conjecture 1.5 of https://arxiv.org/html/2009.11077. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ U : Set (Fin n), ContractibleSpace (IndependenceRealization G U) ∨
        ∃ d : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (IndependenceRealization G U) (SphereIn d))) ↔
      ¬ HasForbiddenCycle G := by
  sorry

end OMA.S_arxiv_2009_11077
