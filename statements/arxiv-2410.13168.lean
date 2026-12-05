import Mathlib

/-!
# Degree of a connected plain graph

Leo Yoshioka, *On hidden face contributions of configuration space integrals
for long embeddings*, Lemma 2.43.
https://arxiv.org/abs/2410.13168

The degree of a connected plain graph is determined by its order, first Betti
number and defect. The endpoint presentation permits both loops and parallel
edges, as in Definition 2.1. The first Betti number is computed by the Euler
formula for a connected graph, as in Notation 2.3.
-/

namespace OMA.S_arxiv_2410_13168

noncomputable def valence {E V : Type*} (ends : E → V × V) (v : V) : ℕ :=
  Nat.card {e : E ⊕ E // Sum.elim (fun e => (ends e).1) (fun e => (ends e).2) e = v}

structure ConnectedPlainGraph (W B D S : Type*) where
  dashed : D → (W ⊕ B) × (W ⊕ B)
  solid : S → B × B
  external : Set B
  external_nonempty : external.Nonempty
  white_valence : ∀ w, 3 ≤ valence dashed (Sum.inl w)
  internal_solid : ∀ b ∉ external, 3 ≤ valence solid b
  internal_dashed : ∀ b ∉ external, valence dashed (Sum.inr b) = 0
  connected : ∀ x y, Relation.EqvGen
    (fun a b => (∃ e, dashed e = (a, b)) ∨
      (∃ e, a = Sum.inr (solid e).1 ∧ b = Sum.inr (solid e).2)) x y

variable {W B D S : Type*} [Fintype W] [Fintype B] [Fintype D] [Fintype S]

def ConnectedPlainGraph.order (_ : ConnectedPlainGraph W B D S) : ℤ :=
  (Fintype.card D : ℤ) - Fintype.card W

def ConnectedPlainGraph.firstBetti (_ : ConnectedPlainGraph W B D S) : ℤ :=
  (Fintype.card D : ℤ) + Fintype.card S - Fintype.card W - Fintype.card B + 1

def ConnectedPlainGraph.defect (_ : ConnectedPlainGraph W B D S) : ℤ :=
  2 * (Fintype.card D : ℤ) - 3 * Fintype.card W - Fintype.card B

def ConnectedPlainGraph.degree (_ : ConnectedPlainGraph W B D S) (n j : ℤ) : ℤ :=
  (n - 1) * Fintype.card D + (j - 1) * Fintype.card S -
    n * Fintype.card W - j * Fintype.card B

theorem main : ∀ {W B D S : Type*} [Fintype W] [Fintype B] [Fintype D] [Fintype S]
    (Γ : ConnectedPlainGraph W B D S) (n j : ℕ),
    Γ.degree n j = Γ.order * ((n : ℤ) - j - 2) +
      (Γ.firstBetti - 1) * ((j : ℤ) - 1) + Γ.defect := by
  sorry

end OMA.S_arxiv_2410_13168
