import Mathlib

/-!
# Induced graph embeddings lift to extension graphs

Montserrat Casals-Ruiz, *Embeddability and quasi-isometric classification
of partially commutative groups*, the induced-subgraph implication
in the proof of Corollary 3.
https://arxiv.org/abs/1803.00416

An induced embedding of graphs gives an induced embedding of their
extension graphs. The extension graph has as vertices the conjugates
of the canonical generators of the right-angled Artin group, with edges
between distinct commuting conjugates.
-/

namespace OMA.S_arxiv_1803_00416

def relations {V : Type} (G : SimpleGraph V) : Set (FreeGroup V) :=
  {r | ∃ u v, G.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹}

abbrev ArtinGroup {V : Type} (G : SimpleGraph V) := PresentedGroup (relations G)

def generator {V : Type} (G : SimpleGraph V) (v : V) : ArtinGroup G := PresentedGroup.of v

def ExtensionVertex {V : Type} (G : SimpleGraph V) :=
  {a : ArtinGroup G // ∃ v g, a = g⁻¹ * generator G v * g}

def extensionGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (ExtensionVertex G) where
  Adj a b := a ≠ b ∧ Commute a.val b.val
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

theorem main : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W),
    (G ↪g H) → Nonempty (extensionGraph G ↪g extensionGraph H) := by
  sorry

end OMA.S_arxiv_1803_00416
