import Mathlib
/-! # Boundary at infinity for projective manifolds?
https://mathoverflow.net/questions/309390

Developing-map compactification: close the graph of the developing map in the product of the one-point compactification of the universal cover and projective space. Its points at infinity are precisely the cluster values off compact sets. For an embedded developing domain they recover the ordinary frontier. We state the construction uniformly in the cover X and the compact Hausdorff model P. -/
namespace OMA.S_mo_309390
open Set Topology
noncomputable def graphImage {X P : Type*} [TopologicalSpace X] (d : X → P) : Set (OnePoint X × P) := range (fun x => (OnePoint.some x, d x))
noncomputable def ideal {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] (d : X → P) : Set P := {p | (OnePoint.infty, p) ∈ closure (graphImage d)}
theorem main : ∀ {X P : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace P] [CompactSpace P] [T2Space P] (d : X → P), Continuous d → IsCompact (closure (graphImage d)) ∧ (∀ p, p ∈ ideal d ↔ ∀ K : Set X, IsCompact K → p ∈ closure (d '' Kᶜ)) ∧ (Topology.IsOpenEmbedding d → ideal d = frontier (range d)) := by sorry
end OMA.S_mo_309390
