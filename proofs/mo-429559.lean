import OMAStatements.S_mo_429559
import Mathlib
open IntermediateField
-- Shorter proof: @midnitefox.
theorem OMA.solution : type_of% @OMA.S_mo_429559.main := by
  intro F E _ _ _ a b h
  set K := adjoin F ({a, b} : Set E)
  have : Algebra.FiniteType F K.toSubalgebra := h ▸ .adjoin_of_finite (Set.toFinite _)
  have := finite_of_finite_type_of_isJacobsonRing F K
  have t x (hx : x ∈ ({a, b} : Set E)) :=
    isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨x, subset_adjoin F _ hx⟩ : K))
  grind
