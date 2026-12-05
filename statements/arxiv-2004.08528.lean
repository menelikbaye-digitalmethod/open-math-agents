import Mathlib

namespace OMA.S_arxiv_2004_08528

open SimpleGraph

-- The drawing convention is from statements/opg-mapping-planar-graphs-to-odd-cycles.lean.
/-- `G` has a plane drawing: vertices at distinct points, edges as arcs joining their endpoints,
with arc interiors avoiding all vertices and the interiors of all other arcs. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ) (arc : G.edgeSet → C(unitInterval, ℝ × ℝ)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval, (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 →
      arc e s ≠ arc f t)

/-- Every nonempty induced subgraph has a vertex of degree at most three. -/
def IsThreeDegenerate {V : Type} (H : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, {u : V | u ∈ S ∧ H.Adj v u}.ncard ≤ 3

/-- A subdivision has distinct branch vertices and a path along each edge
of the original graph. The internal vertices avoid all branch vertices
and the internal vertices of all other edge paths. -/
def ContainsSubdivision {d : ℕ} {V : Type} (G : SimpleGraph V)
    (H : SimpleGraph (Fin (d + 1))) : Prop :=
  ∃ (branch : Fin (d + 1) ↪ V)
    (path : ∀ a b : Fin (d + 1), a < b → H.Adj a b → G.Walk (branch a) (branch b)),
    (∀ a b hlt hadj, (path a b hlt hadj).IsPath) ∧
    (∀ a b hlt hadj i, branch i ∈ (path a b hlt hadj).support → i = a ∨ i = b) ∧
    ∀ a b c e hab hce hadj hcedge, (a ≠ c ∨ b ≠ e) →
      ∀ v ∈ (path a b hab hadj).support, v ≠ branch a → v ≠ branch b →
        v ∉ (path c e hce hcedge).support

/-- Diwan's conjecture on subdivisions of planar maximal 3-degenerate graphs.
Maximality is under edge addition on the same vertex set.
Source: https://arxiv.org/html/2004.08528 -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ H : SimpleGraph (Fin (d + 1)),
      IsPlanar H → IsThreeDegenerate H →
      (∀ H' : SimpleGraph (Fin (d + 1)), H ≤ H' → IsThreeDegenerate H' → H' = H) →
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (∀ v : V, d ≤ (G.neighborSet v).ncard) → ContainsSubdivision G H := by
  sorry

end OMA.S_arxiv_2004_08528
