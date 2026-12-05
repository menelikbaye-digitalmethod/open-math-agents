import Mathlib

/-!
# Sum-over-labelings representations of graph polynomials

Source: https://mathoverflow.net/questions/46708/sum-over-labelings-representations-of-graph-polynomials
Credit: @romechenko

The uniform model uses a single finite label set and a single symmetric real
kernel for all graphs. The matching example uses local label sets and a
factor for each edge, as allowed by the formulation in the question.
-/

namespace OMA.S_mo_46708

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev GraphParameter := (n : ℕ) → SimpleGraph (Fin n) → ℝ

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter (fun e => G.Adj e.val.1 e.val.2)

def spanningGraph {n : ℕ} (A : Finset (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ p ∈ A, e = s(p.val.1, p.val.2)}

noncomputable def spinValue {n q : ℕ} (W : Fin q → Fin q → ℝ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ label : Fin n → Fin q, ∏ e ∈ edges G, W (label e.val.1) (label e.val.2)

def HasUniformEdgeModel (f : GraphParameter) : Prop :=
  ∃ q : ℕ, ∃ W : Fin q → Fin q → ℝ, (∀ i j, W i j = W j i) ∧
    ∀ n G, spinValue W G = f n G

noncomputable def randomCluster (q v : ℝ) : GraphParameter :=
  fun _ G => ∑ A ∈ (edges G).powerset,
    q ^ (Nat.card (spanningGraph A).ConnectedComponent) * v ^ A.card

def DisjointEdges {n : ℕ} (A : Finset (Edge n)) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, e ≠ f →
    e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧ e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2

noncomputable def matchingValue {n : ℕ} (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) : ℝ := by
  classical
  exact ∑ A ∈ (edges G).powerset.filter DisjointEdges, ∏ e ∈ A, w e

abbrev LocalLabels {n : ℕ} (G : SimpleGraph (Fin n)) :=
  (u : Fin n) → Option (G.neighborSet u)

def PointsTo {n : ℕ} {G : SimpleGraph (Fin n)} (label : LocalLabels G) (u v : Fin n) : Prop :=
  ∃ x, label u = some x ∧ x.val = v

noncomputable def matchingSpinValue {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Edge n → ℝ) : ℝ := by
  classical
  exact ∑ label : LocalLabels G, ∏ e ∈ edges G,
    if PointsTo label e.val.1 e.val.2 then
      (if PointsTo label e.val.2 e.val.1 then w e else 0)
    else
      (if PointsTo label e.val.2 e.val.1 then 0 else 1)

theorem main :
    (∀ f : GraphParameter, HasUniformEdgeModel f ↔
      ∃ q : ℕ, f 1 ⊥ = (q : ℝ) ∧ 0 ≤ f 4 (SimpleGraph.cycleGraph 4) ∧
        ∀ N : ℕ, ∃ W : Fin q → Fin q → ℝ,
          (∀ i j, W i j = W j i ∧
            |W i j| ≤ Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))) ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N →
            |spinValue W G - f n G| ≤ 1 / ((N : ℝ) + 1)) ∧
    (∀ (n q : ℕ) (v : ℝ) (G : SimpleGraph (Fin n)),
      randomCluster (q : ℝ) v n G =
        spinValue (fun i j : Fin q => 1 + (if i = j then v else 0)) G) ∧
    (∀ q v : ℝ, HasUniformEdgeModel (randomCluster q v) ↔ ∃ m : ℕ, q = (m : ℝ)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ),
      matchingSpinValue G w = matchingValue G w) := by
  sorry

end OMA.S_mo_46708
