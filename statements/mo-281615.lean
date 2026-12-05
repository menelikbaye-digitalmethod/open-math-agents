import Mathlib

/-! Source: https://mathoverflow.net/questions/281615 -/

namespace OMA.S_mo_281615

open scoped unitInterval

/-- Endpoint evaluation on the compact-open path space. -/
def endpoints {X : Type} [TopologicalSpace X] (p : C(I, X)) : X × X := (p 0, p 1)

/-- A product of a real topological vector space and a totally disconnected
space has an endpoint evaluation map open onto its image. The disconnected
factor may itself have nonopen path components. -/
theorem main :
    ∀ (V Z : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [TopologicalSpace Z] [TotallyDisconnectedSpace Z],
    IsOpenMap (fun p : C(I, V × Z) =>
      (⟨endpoints p, Set.mem_range_self p⟩ : Set.range (endpoints (X := V × Z)))) := by sorry

end OMA.S_mo_281615
