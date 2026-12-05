import Mathlib

/-!
# Euler graphs with only three types of cycles mod 4: the class ε013

Source: https://arxiv.org/abs/2006.13480
Suryaprakash Nagoji Rao, "Eulers Graph World -- More Conjectures On Gracefulness
Boundaries-III" (arXiv v1, 24 Jun 2020).

Conjecture 5 (page 22 of the arXiv PDF, section on ε013): "There exists a node of degree two in every graph of
order p>5 from ε013."

Here (Introduction and section "Euler graphs" of the paper): a graph is finite, undirected,
without loops and multiple edges, and "unless otherwise stated a graph is connected"; Euler
graphs "are characterized by the simple criterion that all nodes are of even degree"; and
"We denote by ε ijk the class of Euler graphs with only cycles Cn, n ≡ i,j or k (mod 4),
i,j,k=0,1,2,3; with at least one cycle of each of the three types."

Formalization notes.
* A graph of order p is a `SimpleGraph (Fin p)`.
* `HasCycle G k` says that G contains a cycle C_k (k ≥ 3) as a subgraph: k distinct
  vertices f 0, ..., f (k-1) with f i adjacent to f (i+1), indices mod k (`finRotate k`).
  Cycles here are subgraphs, not necessarily induced, as in the paper.
* `InE013 G`: G is connected, every vertex has even degree, every cycle length is
  ≡ 0, 1 or 3 (mod 4), and there are cycles of length ≡ 0, ≡ 1 and ≡ 3 (mod 4).
* The conjecture: every such G of order p > 5 has a vertex of degree 2.
-/

namespace OMA.S_arxiv_2006_13480

/-- G contains a cycle of length k as a subgraph. -/
def HasCycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i : Fin k, G.Adj (f i) (f (finRotate k i))

/-- G is an Euler graph from the class ε013 of the paper. -/
def InE013 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ (∀ v, Even (G.degree v)) ∧
  (∀ k, HasCycle G k → k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3) ∧
  (∃ k, HasCycle G k ∧ k % 4 = 0) ∧ (∃ k, HasCycle G k ∧ k % 4 = 1) ∧
  (∃ k, HasCycle G k ∧ k % 4 = 3)

/-- Conjecture 5 of the paper. -/
theorem main : ∀ (p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj],
    5 < p → InE013 G → ∃ v, G.degree v = 2 := by
  sorry

end OMA.S_arxiv_2006_13480
