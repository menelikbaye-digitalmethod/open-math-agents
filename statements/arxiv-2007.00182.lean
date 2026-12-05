import Mathlib

namespace OMA.S_arxiv_2007_00182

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

/-- Conjecture 1.4 of Hu and Li. The girth is exactly `p`, and cycles
with lengths strictly above `p` through `p * (p - 2)` are forbidden.
Source: https://arxiv.org/html/2007.00182 -/
theorem main :
    ∀ p : ℕ, p.Prime → 5 ≤ p →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
        G.egirth = (p : ℕ∞) →
        (∀ (v : V) (w : G.Walk v v), w.IsCycle → p < w.length → p * (p - 2) < w.length) →
          Nonempty (G →g cycleGraph p) := by
  sorry

end OMA.S_arxiv_2007_00182
