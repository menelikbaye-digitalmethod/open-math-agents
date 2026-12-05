import Mathlib

/-!
# Characterising sets on which two probability measures coincide

Source: https://mathoverflow.net/questions/145398
Credit: @zarnab222-dev

The source states two facts before asking for a characterisation: it is well known that for two
probability measures mu and nu on a measurable space the family of measurable sets A with
mu(A) = nu(A) is a Dynkin system; and for Omega = {1,2,3,4} with all subsets measurable and
D = {empty set, Omega, all sets containing exactly 2 elements}, any two probability measures which
agree on D are equal.
This states both claims. The first is stated as: there is a Dynkin system (Mathlib
MeasurableSpace.DynkinSystem) whose sets are exactly the measurable sets on which mu and nu agree.
For the second, Omega is Fin 4 with its default measurable space (all subsets measurable), and a set
lies in D when it is empty, the whole space, or has exactly 2 elements (Set.ncard).
-/

namespace OMA.S_mo_145398

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ ν : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
        ∃ D : MeasurableSpace.DynkinSystem Ω, ∀ A, D.Has A ↔ (MeasurableSet A ∧ μ A = ν A)) ∧
    (∀ (μ ν : MeasureTheory.Measure (Fin 4))
        [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν],
        (∀ A : Set (Fin 4), (A = ∅ ∨ A = Set.univ ∨ A.ncard = 2) → μ A = ν A) → μ = ν) := by
  sorry

end OMA.S_mo_145398
