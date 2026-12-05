import Mathlib

/-!
# Critically 3-frustrated signed graphs

Source: https://arxiv.org/abs/2304.10243
Authors: Chiara Cappello, Reza Naserasr, Eckhard Steffen, Zhouningxin Wang
Credit: @marcusbuffett

Conjecture 1.9. For every positive integer `k`, the family of irreducible,
non-decomposable critically `k`-frustrated signed graphs is finite.

Vertex and edge sets are finite. Edges have separate labels, so loops and
multiedges are allowed. As in the paper's families, isolated vertices are
omitted. Bounded total size is equivalent to finiteness up to isomorphism:
with both sizes bounded there are only finitely many endpoint and sign tables.
-/

namespace OMA.S_arxiv_2304_10243

structure SignedGraph (V E : Type) where
  left : E → V
  right : E → V
  negative : E → Bool

namespace SignedGraph

def Incident {V E : Type} (G : SignedGraph V E) (v : V) (e : E) : Prop :=
  G.left e = v ∨ G.right e = v

def Joins {V E : Type} (G : SignedGraph V E) (e : E) (v w : V) : Prop :=
  (G.left e = v ∧ G.right e = w) ∨ (G.left e = w ∧ G.right e = v)

/-- Edges that are negative after switching precisely the vertices colored true. -/
def IsNegative {V E : Type} (G : SignedGraph V E) (color : V → Bool) (e : E) : Bool :=
  G.negative e != (color (G.left e) != color (G.right e))

def weight {V E : Type} (G : SignedGraph V E) (S : Finset E) (color : V → Bool) : ℕ :=
  ∑ e ∈ S, (G.IsNegative color e).toNat

def Frustration {V E : Type} (G : SignedGraph V E) (S : Finset E) (k : ℕ) : Prop :=
  (∀ color, k ≤ G.weight S color) ∧ ∃ color, G.weight S color = k

def Critical {V E : Type} [DecidableEq E] (G : SignedGraph V E) (S : Finset E)
    (k : ℕ) : Prop :=
  G.Frustration S k ∧ ∀ e ∈ S, G.Frustration (S.erase e) (k - 1)

def Decomposable {V E : Type} [Fintype E] [DecidableEq E]
    (G : SignedGraph V E) (k : ℕ) : Prop :=
  ∃ (t : ℕ) (part : E → Fin t) (order : Fin t → ℕ),
    2 ≤ t ∧ (∑ i, order i) = k ∧
    ∀ i, 0 < order i ∧ G.Critical (Finset.univ.filter fun e => part e = i) (order i)

/-- A subdivision can be undone exactly at a vertex incident only with two
    nonempty uniform-sign bundles of the same size to distinct neighbors.
    Switching at the new vertex or at a neighbor only changes the signs of
    whole bundles. -/
def Irreducible {V E : Type} [Fintype E] (G : SignedGraph V E) : Prop :=
  ¬ ∃ (v x y : V) (A B : Finset E) (a b : Bool),
    v ≠ x ∧ v ≠ y ∧ x ≠ y ∧ A.Nonempty ∧ A.card = B.card ∧
    (∀ e ∈ A, G.Joins e v x ∧ G.negative e = a) ∧
    (∀ e ∈ B, G.Joins e v y ∧ G.negative e = b) ∧
    ∀ e, G.Incident v e → e ∈ A ∨ e ∈ B

end SignedGraph

theorem main :
    ∀ k : ℕ, 0 < k → ∃ bound : ℕ,
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (G : SignedGraph V E),
        (∀ v, ∃ e, G.Incident v e) → G.Irreducible →
        G.Critical Finset.univ k → ¬ G.Decomposable k →
        Fintype.card V + Fintype.card E ≤ bound := by
  sorry

end OMA.S_arxiv_2304_10243
