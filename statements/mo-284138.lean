import Mathlib

namespace OMA.S_mo_284138

open CategoryTheory

universe u

noncomputable def representatives (C : CochainComplex (ModuleCat.{u} ℝ) ℤ) :
    CochainComplex (ModuleCat.{u} ℝ) ℤ where
  X i := C.homology i
  d _ _ := 0

theorem main : ∀ (C D : CochainComplex (ModuleCat.{u} ℝ) ℤ) (f : C ⟶ D) [QuasiIso f]
    (degrees : Finset ℤ), (∀ i, FiniteDimensional ℝ (D.X i)) →
    (∀ i ∉ degrees, Subsingleton (D.X i)) →
    ∃ g : representatives C ⟶ C, QuasiIso g ∧ (∀ i, Mono (g.f i)) ∧
      (∀ i, FiniteDimensional ℝ ((representatives C).X i) ∧
        Module.finrank ℝ ((representatives C).X i) ≤ Module.finrank ℝ (D.X i)) ∧
      (∀ i ∉ degrees, Subsingleton ((representatives C).X i)) := by
  sorry

end OMA.S_mo_284138
