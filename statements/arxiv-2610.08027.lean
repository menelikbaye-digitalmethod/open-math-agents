import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.SetTheory.Cardinal.Aleph

namespace OMA.S_arxiv_2610_08027

def categoricalProduct {V : Type} (G H : SimpleGraph V) : SimpleGraph (V × V) :=
  SimpleGraph.fromRel fun a b => G.Adj a.1 b.1 ∧ H.Adj a.2 b.2

/-- The existence assertion in Problem 1.4 for complementary graphs on aleph one. -/
theorem main :
    ∃ (V : Type) (G : SimpleGraph V), Cardinal.mk V = Cardinal.aleph 1 ∧
      ¬ Nonempty (G.Coloring ℕ) ∧ ¬ Nonempty ((Gᶜ).Coloring ℕ) ∧
      let P := categoricalProduct G Gᶜ
      Nonempty (P.Coloring ℕ) ∧ ∀ r : ℕ, ¬ Nonempty (P.Coloring (Fin r)) := by
  sorry

end OMA.S_arxiv_2610_08027
