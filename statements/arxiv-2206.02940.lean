import Mathlib

/-!
# Running time of the K_4^(3)-bootstrap process

Source: https://arxiv.org/abs/2206.02940
Credit: Sudharsan Rajendiran

The authors of arXiv:2206.02940 study the F-bootstrap process for r-uniform hypergraphs, where
F is the complete r-uniform hypergraph on k vertices: starting from H, in each time step every hyperedge
that completes a copy of F is added. They prove that for k = r + 1 the maximum running time on n vertices
is Omega(n^(r-1)), and conjecture that this lower bound is optimal up to a constant factor when r = 3.

We state the conjecture for r = 3, k = 4: there is a constant C such that, for every n and every
3-uniform hypergraph H on the vertex set Fin n, the K_4^(3)-bootstrap process started at H stabilises
after at most C * n^2 steps.

Conventions: a hypergraph is a finset of 3-element subsets of Fin n. One step adds, simultaneously, every
3-set e (not yet present) for which some 4-set S containing e has all its other three 3-subsets in the
current hypergraph. The running time is the least t such that the t-th iterate is a fixed point
(i.e. the number of steps in which new hyperedges are added).
-/

namespace OMA.S_arxiv_2206_02940

open Classical in
/-- One step of the K_4^(3)-bootstrap process: add every 3-set completing a copy of K_4^(3). -/
noncomputable def step {n : ℕ} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H ∪ Finset.univ.filter (fun e : Finset (Fin n) => e.card = 3 ∧
    ∃ S : Finset (Fin n), S.card = 4 ∧ e ⊆ S ∧
      ∀ f ∈ S.powerset, f.card = 3 → f ≠ e → f ∈ H)

/-- Running time: least number of steps after which the process no longer changes. -/
noncomputable def runTime {n : ℕ} (H : Finset (Finset (Fin n))) : ℕ :=
  sInf {t : ℕ | step^[t + 1] H = step^[t] H}

/-- Conjecture (r = 3, k = 4): the maximum running time is O(n^2). -/
theorem main : ∃ C : ℕ, ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = 3) → runTime H ≤ C * n ^ 2 := by
  sorry

end OMA.S_arxiv_2206_02940
