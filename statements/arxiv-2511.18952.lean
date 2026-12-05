import Mathlib

/-!
# Packing spanning mixed arborescences and a large branching

The existence claim in Conjecture 3 of https://arxiv.org/abs/2511.18952.
Edges and arcs have individual labels, so parallel links remain distinct.
-/

namespace OMA.S_arxiv_2511_18952

structure MixedGraph (n e a : ℕ) where
  ends : Sum (Fin e) (Fin a) → Fin n × Fin n
  loopless : ∀ i, (ends i).1 ≠ (ends i).2

abbrev Links (e a : ℕ) := Finset (Sum (Fin e) (Fin a))

def subpartition {n : ℕ} (parts : Finset (Finset (Fin n))) : Prop :=
  (∀ X ∈ parts, X.Nonempty) ∧
    (∀ X ∈ parts, ∀ Y ∈ parts, X ≠ Y → Disjoint X Y)

noncomputable def crossing {n e a : ℕ} (G : MixedGraph n e a)
    (parts : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin e =>
      ∃ X ∈ parts,
        ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card +
    ∑ X ∈ parts, (Finset.univ.filter fun i : Fin a =>
      (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card

def direction {n e a : ℕ} (G : MixedGraph n e a) (reverse : Fin e → Bool) :
    Sum (Fin e) (Fin a) → Fin n × Fin n
  | .inr i => G.ends (.inr i)
  | .inl i => if reverse i then (G.ends (.inl i)).swap else G.ends (.inl i)

def follows {n e a : ℕ} (G : MixedGraph n e a) (reverse : Fin e → Bool)
    (F : Links e a) (x y : Fin n) : Prop :=
  ∃ i ∈ F, direction G reverse i = (x, y)

noncomputable def branching {n e a : ℕ} (G : MixedGraph n e a) (F : Links e a) : Prop := by
  classical
  exact ∃ reverse : Fin e → Bool,
    (∀ y, (F.filter fun i => (direction G reverse i).2 = y).card ≤ 1) ∧
    ∀ x, ¬ Relation.TransGen (follows G reverse F) x x

def adjacent {n e a : ℕ} (G : MixedGraph n e a) (F : Links e a)
    (x y : Fin n) : Prop :=
  ∃ i ∈ F, G.ends i = (x, y) ∨ G.ends i = (y, x)

noncomputable def componentSize {n e a : ℕ} (G : MixedGraph n e a)
    (F : Links e a) (x : Fin n) : ℕ := by
  classical
  exact (F.filter fun i => Relation.ReflTransGen (adjacent G F) x (G.ends i).1).card

def spanningTree {n e a : ℕ} (G : MixedGraph n e a) (F : Links e a) : Prop :=
  branching G F ∧ F.card = n - 1

theorem main :
    ∀ (n e a k d : ℕ) (G : MixedGraph n e a), 2 ≤ n → 1 ≤ d →
      (∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
        (k * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) →
      ∃ (T : Fin k → Links e a) (F : Links e a),
        (∀ i, spanningTree G (T i)) ∧
        (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
        (∀ i, Disjoint (T i) F) ∧ branching G F ∧
        (d - 1) * (n - 1) < d * F.card ∧
        (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x) := by
  sorry

end OMA.S_arxiv_2511_18952
