import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Algebra.Colimit.Module

open Set TopologicalSpace
open scoped Distributions

namespace OMA.S_mo_268727

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open neighborhoods of a compact set, ordered by reverse inclusion. -/
abbrev Neighborhood (K : Compacts E) :=
  ({U : Opens E // (K : Set E) ⊆ (U : Set E)})ᵒᵈ

abbrev onOpen {K : Compacts E} (U : Neighborhood K) :=
  𝓓((OrderDual.ofDual U).1, ℝ) →L[ℝ] ℝ

abbrev onCompact (K : Compacts E) :=
  𝓓_{K}(E, ℝ) →L[ℝ] ℝ

noncomputable def transition {K : Compacts E} (U V : Neighborhood K) (_h : U ≤ V) :
    onOpen U →L[ℝ] onOpen V :=
  (TestFunction.monoCLM ℝ).precomp ℝ

noncomputable def restriction {K : Compacts E} (U : Neighborhood K) :
    onOpen U →L[ℝ] onCompact K :=
  (TestFunction.ofSupportedInCLM ℝ (OrderDual.ofDual U).2).precomp ℝ

/-- The restriction cocone has the colimit universal property in locally convex spaces. -/
theorem main :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Compacts E)
    (W : Type) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
    (F : ∀ U : Neighborhood K, onOpen U →L[ℝ] W),
    (∀ U V (h : U ≤ V) (T : onOpen U), F V (transition U V h T) = F U T) →
    ∃! L : onCompact K →L[ℝ] W, ∀ U T, L (restriction U T) = F U T := by sorry

end OMA.S_mo_268727
