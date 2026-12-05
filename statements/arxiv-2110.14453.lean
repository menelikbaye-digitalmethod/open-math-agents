import Mathlib

/-!
# Total colourings of direct products of cycles

Source: https://arxiv.org/abs/2110.14453 (Castonguay, de Figueiredo, Kowada,
Patrao, Sasaki), Theorem 1 together with the exceptional case C4 x C4.
Credit: @marcusbuffett

A k-total colouring of a graph colours its vertices and edges with k colours so that
adjacent vertices, incident edges, and a vertex and any edge at it get distinct colours.
The direct (tensor, categorical) product of two cycles is 4-regular, so it is Type 1
exactly when it has a total colouring with 4 + 1 = 5 colours. The theorem says that,
for all m, n at least 3, the direct product of the cycles of lengths m and n is
Type 1 unless m = n = 4.

Edge colours are given by a function on ordered pairs of vertices that is symmetric
on edges; its values on non-adjacent pairs are irrelevant.
-/

namespace OMA.S_arxiv_2110_14453

/-- The direct (tensor) product of simple graphs: `(a, b) ~ (c, d)` iff `a ~ c` and `b ~ d`. -/
def directProd {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) :
    SimpleGraph (α × β) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `f` colours the vertices and `g` the edges of `G` with `k` colours, forming a total
colouring. -/
def IsTotalColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) (f : V → Fin k)
    (g : V → V → Fin k) : Prop :=
  (∀ u v, G.Adj u v → g u v = g v u) ∧
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
  (∀ u v, G.Adj u v → f u ≠ g u v) ∧
  (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → g u v ≠ g u w)

/-- `G` has a total colouring with `k` colours. -/
def TotalColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∃ g : V → V → Fin k, IsTotalColoring G k f g

/-- For `m, n ≥ 3`, the direct product of the cycles `C_m` and `C_n` has a total colouring
with five colours (it is Type 1) if and only if it is not `C_4 × C_4`. -/
theorem main :
    ∀ m n : ℕ, 3 ≤ m → 3 ≤ n →
      (TotalColorable (directProd (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n)) 5 ↔
        ¬ (m = 4 ∧ n = 4)) := by sorry

end OMA.S_arxiv_2110_14453
