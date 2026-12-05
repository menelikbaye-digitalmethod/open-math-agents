import Mathlib

/-!
# Edge-ordered forests with almost linear extremal functions

Source: https://arxiv.org/abs/2206.12979, Conjecture 2.
For nonempty forests, the order-chromatic condition is expressed using the
equivalent criterion in Lemma 1.4: a proper bicoloring has a close color class.
The extremal inequality is expressed on every avoiding host, whose edge
count is bounded by (and at its maximum equals) the extremal function.
-/

namespace OMA.S_arxiv_2206_12979

structure OrderedGraph (V E : Type) where
  edge : E → Sym2 V
  injective_edge : Function.Injective edge
  no_loops : ∀ e, ¬ (edge e).IsDiag

def OrderedGraph.graph {V E : Type} (G : OrderedGraph V E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range G.edge)

def OrderedGraph.Close {V E : Type} [LinearOrder E]
    (G : OrderedGraph V E) (v : V) : Prop :=
  ∀ ⦃e f g : E⦄, e < f → f < g → v ∈ G.edge e → v ∈ G.edge g → v ∈ G.edge f

def OrderedGraph.CloseColorClass {V E : Type} [LinearOrder E]
    (G : OrderedGraph V E) : Prop :=
  ∃ c : V → Bool, (∀ ⦃u v⦄, G.graph.Adj u v → c u ≠ c v) ∧
    (∀ v, c v = true → G.Close v)

def OrderedGraph.Contains {V E W F : Type} [LinearOrder E] [LinearOrder F]
    (G : OrderedGraph W F) (H : OrderedGraph V E) : Prop :=
  ∃ v : V ↪ W, ∃ e : E → F, StrictMono e ∧
    ∀ i, (H.edge i).map v = G.edge (e i)

/-- The upper bound in Conjecture 2, with the finite initial segment absorbed
into the constant. -/
def PolylogForestBound : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (H : OrderedGraph V E),
    Nonempty E → H.graph.IsAcyclic → H.CloseColorClass →
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ {W F : Type} [Fintype W] [Fintype F] [LinearOrder F] (G : OrderedGraph W F),
        2 ≤ Fintype.card W → ¬ G.Contains H →
        (Fintype.card F : ℝ) ≤ C * Fintype.card W * Real.log (Fintype.card W : ℝ) ^ k

theorem main : PolylogForestBound := by sorry

end OMA.S_arxiv_2206_12979
