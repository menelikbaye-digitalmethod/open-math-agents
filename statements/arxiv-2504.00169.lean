import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Pi

/-!
# Counterexamples to reconstruction from subgraph compositions

Source: https://arxiv.org/abs/2504.00169, Figure 5 and the counterexample in Theorem 24
(Antoine Dailly and Tuomo Lehtilä).
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2504_00169

open scoped BigOperators

/-- The connected induced subgraphs of order t, represented by their vertex sets. -/
def connectedSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun s => s.card = t ∧ (G.induce (s : Set (Fin n))).Connected)

/-- The number of occurrences of each label on a given set of vertices. -/
def composition {n : ℕ} (label : Fin n → Fin 2) (s : Finset (Fin n)) (a : Fin 2) : ℕ :=
  (s.filter (fun v => label v = a)).card

def multisetComposition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (label : Fin n → Fin 2) (t : ℕ) : Multiset (Fin 2 → ℕ) :=
  (connectedSets G t).val.map (composition label)

def sumComposition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (label : Fin n → Fin 2) (t : ℕ) (a : Fin 2) : ℕ :=
  ∑ s ∈ connectedSets G t, composition label s a

def LabelIsomorphic {n : ℕ} (G : SimpleGraph (Fin n)) (f g : Fin n → Fin 2) : Prop :=
  ∃ e : G ≃g G, ∀ v, f v = g (e v)

instance pathAdjDec (n : ℕ) : DecidableRel (SimpleGraph.pathGraph n).Adj := fun u v =>
  decidable_of_iff' (u.val + 1 = v.val ∨ v.val + 1 = u.val) SimpleGraph.pathGraph_adj

/-- A path on the first four vertices, with vertex four adjacent to every other vertex. -/
def gem : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 4 ∨ v = 4 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm := ⟨by
    intro u v h
    simpa [ne_comm, or_comm, or_left_comm] using h⟩
  loopless := ⟨by simp⟩

instance gemAdjDec : DecidableRel gem.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 4 ∨ v = 4 ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val)))

/-- The gem has equal multiset-compositions, and the path on four vertices has equal
sum-compositions, for two labelings in each case that no graph automorphism identifies. -/
theorem main :
    (∃ f g : Fin 5 → Fin 2, (∀ t, multisetComposition gem f t = multisetComposition gem g t) ∧
      ¬ LabelIsomorphic gem f g) ∧
    (∃ f g : Fin 4 → Fin 2,
      (∀ t a, sumComposition (SimpleGraph.pathGraph 4) f t a =
        sumComposition (SimpleGraph.pathGraph 4) g t a) ∧
      ¬ LabelIsomorphic (SimpleGraph.pathGraph 4) f g) := by
  sorry

end OMA.S_arxiv_2504_00169
