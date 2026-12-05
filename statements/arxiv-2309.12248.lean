import Mathlib

/-!
# Optimal 2-splits for rigidity circuits

Source: https://arxiv.org/abs/2309.12248, Section 5.

This is the number-of-indeterminates part of the optimal 2-split conjecture.
It asks whether starting with a 2-split can always attain the minimum peak
number of variables among the proper circuit polynomials in a complete
combinatorial resultant tree. Each circuit polynomial has one variable per
edge, as in Section 2.
-/

namespace OMA.S_arxiv_2309_12248

abbrev Edge (n : ℕ) := Fin n × Fin n

def endpoints {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.1, e.2}

structure Graph (n : ℕ) where
  vertices : Finset (Fin n)
  edges : Finset (Edge n)
  deriving DecidableEq

def inducedEdges {n : ℕ} (G : Graph n) (S : Finset (Fin n)) : Finset (Edge n) :=
  G.edges.filter fun e => endpoints e ⊆ S

/-- Laman's count for a spanning circuit, with each undirected edge stored increasingly. -/
def Circuit {n : ℕ} (G : Graph n) : Prop :=
  4 ≤ G.vertices.card ∧
  (∀ e ∈ G.edges, e.1 < e.2 ∧ endpoints e ⊆ G.vertices) ∧
  G.edges.card = 2 * G.vertices.card - 2 ∧
  ∀ S ∈ G.vertices.powerset, 2 ≤ S.card → S ≠ G.vertices →
    (inducedEdges G S).card ≤ 2 * S.card - 3

structure Decomposition {n : ℕ} (G : Graph n) where
  left : Graph n
  right : Graph n
  eliminated : Edge n
  left_circuit : Circuit left
  right_circuit : Circuit right
  left_smaller : left.vertices.card < G.vertices.card
  right_smaller : right.vertices.card < G.vertices.card
  shared : eliminated ∈ left.edges ∩ right.edges
  union_vertices : left.vertices ∪ right.vertices = G.vertices
  resultant : (left.edges ∪ right.edges).erase eliminated = G.edges

/-- In a 2-split the sides share just the two endpoints of the eliminated edge. -/
def IsTwoSplit {n : ℕ} {G : Graph n} (D : Decomposition G) : Prop :=
  D.left.vertices ∩ D.right.vertices = endpoints D.eliminated

/-- A valid continuation reaches a K₄ at every leaf of the resultant tree. -/
inductive HasCRTree {n : ℕ} : Graph n → Prop
  | leaf {G} (hc : Circuit G) (hfour : G.vertices.card = 4) : HasCRTree G
  | split {G} (hc : Circuit G) (D : Decomposition G)
      (hl : HasCRTree D.left) (hr : HasCRTree D.right) : HasCRTree G

def Completes {n : ℕ} {G : Graph n} (D : Decomposition G) : Prop :=
  HasCRTree D.left ∧ HasCRTree D.right

/-- Every circuit polynomial has one indeterminate per edge. The children are the
largest proper circuits of their respective subtrees. -/
def PeakVariables {n : ℕ} {G : Graph n} (D : Decomposition G) : ℕ :=
  max D.left.edges.card D.right.edges.card

/-- The number-of-indeterminates version of the optimal-2-split conjecture in Section 5. -/
def TwoSplitsMinimizePeak : Prop :=
  ∀ (n : ℕ) (G : Graph n), Circuit G →
    (∃ D : Decomposition G, IsTwoSplit D ∧ Completes D) →
    ∃ D : Decomposition G, IsTwoSplit D ∧ Completes D ∧
      ∀ E : Decomposition G, Completes E → PeakVariables D ≤ PeakVariables E

theorem main : TwoSplitsMinimizePeak := by sorry

end OMA.S_arxiv_2309_12248
