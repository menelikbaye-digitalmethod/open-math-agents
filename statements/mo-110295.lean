import Mathlib

/-! # Research in Algebraic Geometry involving Filters
Source: https://mathoverflow.net/questions/110295 -/
namespace OMA.S_mo_110295
open PrimeSpectrum
/-- Proper prime filters of closed sets with a least member. -/
structure FixedPrimeFilter (X : Type*) [TopologicalSpace X] where
  sets : Set (Set X)
  closed : ∀ Z ∈ sets, IsClosed Z
  univ_mem : Set.univ ∈ sets
  empty_not_mem : ∅ ∉ sets
  upward : ∀ {Z W}, Z ∈ sets → IsClosed W → Z ⊆ W → W ∈ sets
  inter_mem : ∀ {Z W}, Z ∈ sets → W ∈ sets → Z ∩ W ∈ sets
  prime : ∀ {Z W}, IsClosed Z → IsClosed W → Z ∪ W ∈ sets → Z ∈ sets ∨ W ∈ sets
  fixed : ∃ Z ∈ sets, ∀ W ∈ sets, Z ⊆ W

instance (X : Type*) [TopologicalSpace X] : TopologicalSpace (FixedPrimeFilter X) :=
  TopologicalSpace.generateFrom {U | ∃ Z : Set X, IsClosed Z ∧ U = {F | Z ∉ F.sets}}

theorem main : ∀ (R : Type*) [CommRing R],
    ∃ e : PrimeSpectrum R ≃ₜ FixedPrimeFilter (PrimeSpectrum R),
      (∀ p Z, Z ∈ (e p).sets ↔ IsClosed Z ∧ p ∈ Z) ∧
      (∀ F f, f ∈ (e.symm F).asIdeal ↔ zeroLocus ({f} : Set R) ∈ F.sets) := by
  sorry
end OMA.S_mo_110295
