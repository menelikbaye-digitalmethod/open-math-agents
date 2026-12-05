import Mathlib

/-!
# Retaining edges in random subgraphs of bounded treewidth

Source: https://mathoverflow.net/questions/91503/subgraphs-of-bounded-tree-width-and-preserving-edges-of-original-graph
Credit: @romechenko

For a fixed bound on treewidth, the first assertion gives the best
retention guarantee uniform over all graphs on the given number of
vertices. The second assertion is a finite minimax criterion for a
specified graph. Distributions are masses on spanning subgraphs, since
adding omitted vertices as isolated vertices does not increase treewidth.
-/

namespace OMA.S_mo_91503

open scoped BigOperators

def HasTreewidthAtMost {n : ℕ} (H : SimpleGraph (Fin n)) (w : ℕ) : Prop :=
  ∃ m : ℕ, ∃ T : SimpleGraph (Fin m), T.IsTree ∧
    ∃ bag : Fin m → Finset (Fin n),
      (∀ i, (bag i).card ≤ w + 1) ∧
      (∀ u v, H.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
      ∀ v, (T.induce {i | v ∈ bag i}).Connected

noncomputable def CanRetain {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) (p : ℝ) : Prop := by
  classical
  exact p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ μ : SimpleGraph (Fin n) → ℝ,
      (∀ H, 0 ≤ μ H) ∧ (∑ H, μ H) = 1 ∧
      (∀ H, μ H ≠ 0 → H ≤ G ∧ HasTreewidthAtMost H w) ∧
      ∀ e ∈ G.edgeSet, p ≤ ∑ H, if e ∈ H.edgeSet then μ H else 0

def IsEdgeDistribution {n : ℕ} (G : SimpleGraph (Fin n)) (weights : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ e, 0 ≤ weights e) ∧ (∀ e ∉ G.edgeSet, weights e = 0) ∧ (∑ e, weights e) = 1

noncomputable def edgeMass {n : ℕ} (H : SimpleGraph (Fin n)) (weights : Sym2 (Fin n) → ℝ) : ℝ := by
  classical
  exact ∑ e, if e ∈ H.edgeSet then weights e else 0

noncomputable def worstCaseRetention (n w : ℕ) : ℝ :=
  1 - ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ)

theorem main :
    (∀ n w : ℕ,
      (∀ G : SimpleGraph (Fin n), CanRetain G w (worstCaseRetention n w)) ∧
      ∀ p : ℝ, CanRetain (⊤ : SimpleGraph (Fin n)) w p → p ≤ worstCaseRetention n w) ∧
    ∀ (n w : ℕ) (G : SimpleGraph (Fin n)) (p : ℝ), p ∈ Set.Icc (0 : ℝ) 1 →
      (CanRetain G w p ↔
        ∀ weights, IsEdgeDistribution G weights →
          ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧
            p ≤ edgeMass H weights) := by
  sorry

end OMA.S_mo_91503
