import Mathlib

/-!
# Complements of trees and of particular classes of trees

Source: https://mathoverflow.net/questions/415193/what-classes-of-graphs-result-from-overlinet
Cross-post: https://math.stackexchange.com/questions/4370420/what-classes-of-graphs-result-from-overlinet
Credit: @romechenko

The maximality characterization is due to Dániel Garamvölgyi in the cross-post.
The chordality criterion is also recorded in Bonomo, Durán, Grippo and Safe,
"Partial characterizations of coordinated graphs: Line graphs and complements of forests".
-/

namespace OMA.S_mo_415193

open SimpleGraph

/-- Every partition into two nonempty parts has a missing cross-edge. -/
def NoSpanningBiclique {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ v ∈ Sᶜ, ¬ G.Adj u v

noncomputable def codegree {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (Gᶜ.neighborSet v)

def deleteCodegreeOne {V : Type*} (G : SimpleGraph V) :
    SimpleGraph {v : V // codegree G v ≠ 1} :=
  G.induce {v | codegree G v ≠ 1}

/-- Allow an empty path when applying a leaf-removal operation. -/
def PathShape {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, Nonempty (pathGraph n ≃g G)

def Chordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, ¬ Nonempty (cycleGraph (k + 4) ↪g G)

/-- A central vertex joined to three disjoint paths of length k. -/
def spiderAdj {k : ℕ} : Option (Fin 3 × Fin k) → Option (Fin 3 × Fin k) → Prop
  | none, none => False
  | none, some x => x.2.val = 0
  | some x, none => x.2.val = 0
  | some x, some y =>
      x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)

def spider (k : ℕ) : SimpleGraph (Option (Fin 3 × Fin k)) where
  Adj := spiderAdj
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [spiderAdj, eq_comm, or_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp [spiderAdj]

/--
Graph complements of trees are the maximal graphs with no spanning biclique.
They are co-bipartite, and the complement of a tree is chordal exactly when
the tree has diameter at most three. The degree and forbidden-induced-subgraph
conditions distinguish path, caterpillar, and lobster complements.
-/
theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      (Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
        ∀ H : SimpleGraph (Fin n), G ≤ H → NoSpanningBiclique H → G = H)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), Gᶜ.IsTree →
      (∃ c : Fin n → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v) ∧
      (Chordal G ↔ Gᶜ.diam ≤ 3) ∧
      (2 ≤ n → (¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧
        ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w)) ∧
      (PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2) ∧
      (PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G)) ∧
      (PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
        ¬ Nonempty ((spider 3)ᶜ ↪g G))) := by
  sorry

end OMA.S_mo_415193
