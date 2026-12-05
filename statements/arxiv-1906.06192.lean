import Mathlib

/-!
# Degree sequences after edge addition and deletion in complete multigraphs

Source: https://arxiv.org/abs/1906.06192, Section 2, Claims 1–8. The smaller
graph is placed on the same vertex set by padding it with isolated vertices.
The three permitted supports are a clique, a complete bipartite graph, and a
threshold graph. For threshold graphs we use the paper's degree-ordered
neighborhood inclusion. Adding or deleting a graph adds or deletes its parallel
copies of each edge. Deletion requires those copies to be present. We sort the
result in nonincreasing order after computing the degrees, as in the examples.
-/
namespace OMA.S_arxiv_1906_06192

abbrev Multiplicities (n : ℕ) := Fin n → Fin n → ℕ

def degree {n : ℕ} (M : Multiplicities n) (v : Fin n) : ℕ := ∑ w, M v w

noncomputable def copies {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) : Multiplicities n := by
  classical exact fun v w => if G.Adj v w then a else 0

def complete (n μ : ℕ) : Multiplicities n := fun v w => if w = v then 0 else μ

def ordered {n : ℕ} (d : Fin n → ℕ) : List ℕ :=
  ((Finset.univ : Finset (Fin n)).val.map d).sort (· ≥ ·)

def permitted {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∃ S : Finset (Fin n), S.card < n ∧ ∀ v w,
    G.Adj v w ↔ v ≠ w ∧ v ∈ S ∧ w ∈ S) ∨
  (∃ A B : Finset (Fin n), Disjoint A B ∧ ∀ v w,
    G.Adj v w ↔ (v ∈ A ∧ w ∈ B) ∨ (v ∈ B ∧ w ∈ A)) ∨
  (∀ v w, degree (copies G 1) v ≤ degree (copies G 1) w →
    ∀ z, z ≠ v → z ≠ w → G.Adj v z → G.Adj w z)

theorem main : ∀ (n μ a : ℕ) (G : SimpleGraph (Fin n)), permitted G →
    (ordered (degree (fun v w => complete n μ v w + copies G a v w)) =
      ordered (fun v => μ * (n-1) + degree (copies G a) v)) ∧
    ((∀ v w, copies G a v w ≤ complete n μ v w) →
      ordered (degree (fun v w => complete n μ v w - copies G a v w)) =
      ordered (fun v => μ * (n-1) - degree (copies G a) v)) := by sorry

end OMA.S_arxiv_1906_06192
