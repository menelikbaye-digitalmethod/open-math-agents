import Mathlib

/-!
# When induced minors are always induced topological minors

Source: https://mathoverflow.net/questions/380218/induced-minors-and-induced-topological-minors
Credit: @romechenko

For a subcubic target it is enough to test bounded graphs obtained by splitting
one vertex of a subdivision. The last clause gives a separate test for the
line graph of the one-subdivision from the question.
-/

namespace OMA.S_mo_380218

open SimpleGraph

structure FiniteGraph where
  order : ℕ
  graph : SimpleGraph (Fin order)

noncomputable def degree (G : FiniteGraph) (u : Fin G.order) : ℕ :=
  Nat.card (G.graph.neighborSet u)

def ContractEdge (G H : FiniteGraph) (u v : Fin G.order) : Prop :=
  G.graph.Adj u v ∧ ∃ f : Fin G.order → Fin H.order, Function.Surjective f ∧
    (∀ x y, f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧
    ∀ a b, H.graph.Adj a b ↔ a ≠ b ∧
      ∃ x y, f x = a ∧ f y = b ∧ G.graph.Adj x y

def Contraction (G H : FiniteGraph) : Prop :=
  ∃ u v, ContractEdge G H u v

/-- Suppressing a degree-two vertex reverses a subdivision of a single edge. -/
def Suppression (G H : FiniteGraph) : Prop :=
  ∃ z x y : Fin G.order, x ≠ y ∧ ¬ G.graph.Adj x y ∧
    (∀ w, G.graph.Adj z w ↔ w = x ∨ w = y) ∧
    ∃ f : Fin H.order ↪ Fin G.order, Set.range f = {w | w ≠ z} ∧
      ∀ a b, H.graph.Adj a b ↔ a ≠ b ∧
        (G.graph.Adj (f a) (f b) ∨ (G.graph.Adj (f a) z ∧ G.graph.Adj (f b) z))

def IsSubdivision (H S : FiniteGraph) : Prop :=
  Relation.ReflTransGen
    (fun G G' => Suppression G G' ∨ Nonempty (G.graph ≃g G'.graph)) S H

def IsInducedMinor (H G : FiniteGraph) : Prop :=
  Relation.ReflTransGen
    (fun G G' => Contraction G G' ∨ Nonempty (G'.graph ↪g G.graph)) G H

def IsInducedTopologicalMinor {V : Type*} (H : FiniteGraph) (G : SimpleGraph V) : Prop :=
  ∃ S : FiniteGraph, IsSubdivision H S ∧ Nonempty (S.graph ↪g G)

def HasUniversalImplication (H : FiniteGraph) : Prop :=
  ∀ G : FiniteGraph, IsInducedMinor H G → IsInducedTopologicalMinor H G.graph

def incidenceAdj (G : FiniteGraph) :
    (Fin G.order ⊕ G.graph.edgeSet) → (Fin G.order ⊕ G.graph.edgeSet) → Prop
  | .inl u, .inr e => u ∈ (e : Sym2 (Fin G.order))
  | .inr e, .inl u => u ∈ (e : Sym2 (Fin G.order))
  | _, _ => False

def oneSubdivision (G : FiniteGraph) : SimpleGraph (Fin G.order ⊕ G.graph.edgeSet) where
  Adj := incidenceAdj G
  symm := by
    constructor
    intro a b
    cases a <;> cases b <;> simp [incidenceAdj]
  loopless := by
    constructor
    intro a
    cases a <;> simp [incidenceAdj]

def DegreeTwoContraction (G H : FiniteGraph) : Prop :=
  ∃ u v, ContractEdge G H u v ∧ degree G u = 2 ∧ degree G v = 2 ∧
    ¬ ∃ w, G.graph.Adj u w ∧ G.graph.Adj v w

theorem main :
    (∀ H : FiniteGraph, HasUniversalImplication H ↔
      (∀ u, degree H u ≤ 3) ∧
      ∀ G S : FiniteGraph, G.order ≤ H.order + 4 → Contraction G S →
        IsSubdivision H S → IsInducedTopologicalMinor H G.graph) ∧
    (∀ H : FiniteGraph, (∀ u, degree H u ≤ 2) → HasUniversalImplication H) ∧
    (∀ H : FiniteGraph, HasUniversalImplication H →
      ∀ u, degree H u = 3 → ∃ v w, H.graph.Adj u v ∧ H.graph.Adj u w ∧ H.graph.Adj v w) ∧
    (∀ H : FiniteGraph, IsInducedTopologicalMinor H (oneSubdivision H).lineGraph ↔
      ∃ F T : FiniteGraph, Nonempty (SimpleGraph.Copy F.graph (oneSubdivision H)) ∧
        Relation.ReflTransGen DegreeTwoContraction F T ∧ Nonempty (T.graph.lineGraph ≃g H.graph)) := by
  sorry

end OMA.S_mo_380218
