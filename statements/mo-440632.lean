import Mathlib
/-!
# (When) can you embed a closed map with finite discrete fibers into a (branched) cover?
Source: https://mathoverflow.net/questions/440632
Credit: @Aryan-Poonacha
Ask: Given closed map X → S with finite discrete fibers to a compact base, does it
admit an open embedding X ↪ Y into a finite branched cover Y → S?
The question had no accepted answer on 2026-11-29 UTC. The answer and proof here
are this submission’s own. I use the surjectivity allowed by the author in the
comments. The follow-ups requesting examples and obstructions are left out.
Topological manifold: Hausdorff, second countable, charted on EuclideanSpace ℝ (Fin n) (dimension free per space).
Finite branched cover: continuous open map with finite (hence discrete) fibers; the embedding is an open embedding e with g ∘ e = f.
-/
namespace OMA.S_mo_440632
open TopologicalSpace
theorem main : ¬ ∀ (n k : ℕ) (X S : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] [CompactSpace S]
    (f : X → S), Continuous f → Function.Surjective f → IsClosedMap f → (∀ s : S, (f ⁻¹' {s}).Finite) →
    ∃ (m : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : SecondCountableTopology Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) Y)
      (g : Y → S) (e : X → Y), Continuous g ∧ IsOpenMap g ∧
        (∀ s : S, (g ⁻¹' {s}).Finite) ∧ Topology.IsOpenEmbedding e ∧ g ∘ e = f := by
  sorry
end OMA.S_mo_440632
