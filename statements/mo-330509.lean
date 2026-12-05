import Mathlib

/-!
# Size of a one-factor

The question observes that a one-factor on n vertices has n/2 edges. We
formalize this as 2|E| = n for a finite simple graph in which every vertex
has degree one. This is the relevant color-class count in that special case.

Source: https://mathoverflow.net/questions/330509
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_330509

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.edgeFinset.card

noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact G.degree v

theorem main : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (∀ v, vertexDegree G v = 1) → 2 * edgeCount G = n := by sorry

end OMA.S_mo_330509