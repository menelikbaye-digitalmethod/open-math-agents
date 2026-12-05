import Mathlib

/-!
# Bipartite vertex cover with simultaneous cost and cardinality bounds

Source: https://mathoverflow.net/questions/429002
Credit: @edjez

The decision problem has a certificate consisting of the two selected vertex
sets. Both budget inequalities and edge coverage are checkable in polynomial
time. The theorem gives an explicit reduction from CLIQUE, even when the
costs on one side are one and the costs on the other are zero.

Use the incidence graph of the input simple graph. Its parts are the original
vertices and its two-element edges. The new graph has exactly twice as many
incidences as the original graph has edges. Clique sizes below four can be
tested directly in polynomial time. Fewer than k choose two edges give an
immediate negative CLIQUE instance. Thus an algorithm polynomial in the
vertex-cover input size would decide CLIQUE in polynomial time.
-/

namespace OMA.S_mo_429002

/-- Selected left and right vertices must cover every edge and meet both budgets. -/
def BudgetCover {L R : Type} (left : Finset L) (right : Finset R)
    (adj : L → R → Prop) (costL : L → ℕ) (costR : R → ℕ) (C S : ℕ) : Prop :=
  ∃ X ⊆ left, ∃ Y ⊆ right,
    (∀ x ∈ left, ∀ e ∈ right, adj x e → x ∈ X ∨ e ∈ Y) ∧
    (∑ x ∈ X, costL x) + (∑ e ∈ Y, costR e) ≤ C ∧ X.card + Y.card ≤ S

theorem main : ∀ (n k : ℕ) (E : Finset (Finset (Fin n))),
    (∀ e ∈ E, e.card = 2) → 4 ≤ k → k.choose 2 ≤ E.card →
    ((∃ X : Finset (Fin n), X.card = k ∧ X.powersetCard 2 ⊆ E) ↔
      BudgetCover Finset.univ E (fun x e => x ∈ e) (fun _ => 1) (fun _ => 0)
        k (k + E.card - k.choose 2)) ∧
    (∑ e ∈ E, e.card) = 2 * E.card := by
  sorry

end OMA.S_mo_429002
