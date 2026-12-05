import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Vertex-critical graphs whose Hadwiger number rises under identification

Source — https://mathoverflow.net/questions/289501

A complete minor is specified by nonempty connected branch sets with an edge
between each pair of sets. To identify nonadjacent vertices u and v, delete v
and give u all of v's former neighbors.
-/

namespace OMA.S_mo_289501

def HasCompleteMinor {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ branch : Fin k → Set V,
    (∀ i, (G.induce (branch i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (branch i) (branch j)) ∧
    ∀ i j, i ≠ j → ∃ a ∈ branch i, ∃ b ∈ branch j, G.Adj a b

noncomputable def hadwigerNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup { k | HasCompleteMinor G k }

def identify {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph { x : V // x ≠ v } :=
  SimpleGraph.fromRel fun x y =>
    G.Adj x.val y.val ∨ (x.val = u ∧ G.Adj v y.val)

theorem main :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n ∧
      (∃ u v, u ≠ v ∧ ¬ G.Adj u v) ∧
      (∀ v, (G.induce {x | x ≠ v}).chromaticNumber < G.chromaticNumber) ∧
      ∀ u v, u ≠ v → ¬ G.Adj u v → hadwigerNumber G < hadwigerNumber (identify G u v) := by
  sorry

end OMA.S_mo_289501
