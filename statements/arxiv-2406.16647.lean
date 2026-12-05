import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card

namespace OMA.S_arxiv_2406_16647

abbrev FiniteGraph := Σ n : ℕ, SimpleGraph (Fin n)

def IsMinorModel (H G : FiniteGraph) (B : Fin H.1 → Set (Fin G.1)) : Prop :=
  (∀ u, (G.2.induce (B u)).Connected) ∧
  (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
  (∀ u v, H.2.Adj u v → ∃ a ∈ B u, ∃ b ∈ B v, G.2.Adj a b)

def IsMinor (H G : FiniteGraph) : Prop :=
  ∃ B : Fin H.1 → Set (Fin G.1), IsMinorModel H G B

def MinorClosed (C : Set FiniteGraph) : Prop :=
  ∀ H G, G ∈ C → IsMinor H G → H ∈ C

def Packs (H G : FiniteGraph) (k : ℕ) : Prop :=
  ∃ B : Fin k → Fin H.1 → Set (Fin G.1),
    (∀ i, IsMinorModel H G (B i)) ∧
    (∀ i j, i ≠ j → ∀ u v, Disjoint (B i u) (B j v))

def Covers (H G : FiniteGraph) (S : Finset (Fin G.1)) : Prop :=
  ∀ B : Fin H.1 → Set (Fin G.1), IsMinorModel H G B →
    ∃ u : Fin H.1, ∃ a ∈ S, a ∈ B u

/-- The packing threshold and the transversal bound use the same graph class. -/
def HasErdosPosaProperty (H : FiniteGraph) (C : Set FiniteGraph) : Prop :=
  ∃ f : ℕ → ℕ, ∀ G ∈ C, ∀ k : ℕ,
    Packs H G k ∨ ∃ S : Finset (Fin G.1), S.card ≤ f k ∧ Covers H G S

/-- A minor-monotone parameter delineating the Erdős–Pósa property, Conjecture 1.1. -/
theorem main :
    ∀ H : FiniteGraph, ∃ p : FiniteGraph → ℕ,
      (∀ A B, IsMinor A B → p A ≤ p B) ∧
      ∀ C : Set FiniteGraph, MinorClosed C →
        (HasErdosPosaProperty H C ↔ ∃ b : ℕ, ∀ G ∈ C, p G ≤ b) := by
  sorry

end OMA.S_arxiv_2406_16647
