import Mathlib

/-! Are convolution algebras ever "topologically noetherian"?
https://mathoverflow.net/questions/185741 -/
namespace OMA.S_mo_185741

/-- The coefficient topology on the power-series model of the completed
characteristic-two group algebra of the procyclic pro-2 group. -/
noncomputable def coeffTopology : TopologicalSpace (PowerSeries (ZMod 2)) :=
  TopologicalSpace.induced (fun f n => PowerSeries.coeff n f) inferInstance

/-- Every closed submodule of a topologically finitely generated Hausdorff
continuous module over the completed algebra is topologically finitely generated. -/
theorem main :
    letI := coeffTopology
    ∀ (M : Type) [AddCommGroup M] [Module (PowerSeries (ZMod 2)) M]
      [TopologicalSpace M] [T2Space M] [ContinuousAdd M]
      [ContinuousSMul (PowerSeries (ZMod 2)) M],
      (∃ s : Finset M, closure (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M) = Set.univ) →
      ∀ N : Submodule (PowerSeries (ZMod 2)) M, IsClosed (N : Set M) →
        ∃ s : Finset M, closure (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M) = (N : Set M) := by sorry
end OMA.S_mo_185741
