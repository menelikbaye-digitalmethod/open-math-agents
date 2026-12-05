import Mathlib

/-!
# The clique-bootstrap percolation threshold

Bartha and Kolesnik, "Weakly saturated random graphs,"
https://arxiv.org/abs/2007.14716, conjecture that their clique-threshold
upper bound for cliques of order at least five is sharp up to constants.
-/

namespace OMA.S_arxiv_2007_14716

abbrev Edge (n : ℕ) := Fin n × Fin n

def allEdges (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1 < e.2

def cliqueEdges {n : ℕ} (vertices : Finset (Fin n)) : Finset (Edge n) :=
  (allEdges n).filter fun e => e.1 ∈ vertices ∧ e.2 ∈ vertices

def addEdges {n : ℕ} (r : ℕ) (edges : Finset (Edge n)) : Finset (Edge n) :=
  edges ∪ (allEdges n).filter fun e =>
    ∃ vertices : Finset (Fin n),
      vertices.card = r ∧ e ∈ cliqueEdges vertices ∧
      (cliqueEdges vertices).erase e ⊆ edges

def percolates {n : ℕ} (r : ℕ) (edges : Finset (Edge n)) : Prop :=
  ((addEdges r)^[ (allEdges n).card ]) edges = allEdges n

noncomputable def percolationProbability (n r : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ edges ∈ (allEdges n).powerset.filter (percolates r),
    p ^ edges.card * (1 - p) ^ ((allEdges n).card - edges.card)

noncomputable def critical (n r : ℕ) : ℝ :=
  sInf {p : ℝ | 0 < p ∧ p ≤ 1 ∧ (1 : ℝ) / 2 ≤ percolationProbability n r p}

noncomputable def scale (n r : ℕ) : ℝ :=
  (n : ℝ) ^ (-((r : ℝ) - 2) / ((Nat.choose r 2 : ℝ) - 2))

theorem main :
    ∀ r : ℕ, 5 ≤ r →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
        c * scale n r ≤ critical n r ∧ critical n r ≤ C * scale n r := by
  sorry

end OMA.S_arxiv_2007_14716
