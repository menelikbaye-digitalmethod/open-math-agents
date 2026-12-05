import Mathlib

/-!
# Graphs whose pairs are separated by symmetric cuts

Source: https://mathoverflow.net/questions/458322
Credit: @romechenko

On a connected component with an edge, the symmetric cuts give the mirror
cuts of Tilen Marc's mirror graphs (https://arxiv.org/abs/1609.00591).
The component classification uses the canonical generators of a finite
Coxeter group. Isolated vertices in a nontrivial graph must be paired.
-/

namespace OMA.S_mo_458322

/-- A symmetric cut has an involution exchanging the two sides. A crossing
edge must join a vertex to its image. -/
def HasSeparatingSymmetricCut {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ (S : Set V) (f : G ≃g G), u ∈ S ∧ v ∉ S ∧ Function.Involutive f ∧
    (∀ x : V, f x ∈ S ↔ x ∉ S) ∧
    ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → f x = y

def IsCoxeterCayleyGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (M : CoxeterMatrix (Fin k)) (e : V ≃ M.Group),
    ∀ x y : V, G.Adj x y ↔ ∃ i : Fin k, e y = e x * M.toCoxeterSystem.simple i

def Isolated {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∀ y : V, ¬ G.Adj x y

/-- The connected components are Coxeter Cayley graphs, with the parity
condition needed to exchange the isolated vertices across any cut. -/
theorem main :
    ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      (∀ u v : V, u ≠ v → HasSeparatingSymmetricCut G u v) ↔
      (∀ r : V, IsCoxeterCayleyGraph (G.induce {v | G.Reachable r v})) ∧
      (Nat.card V ≤ 1 ∨ Even (Nat.card {x : V // Isolated G x})) := by
  sorry

end OMA.S_mo_458322
