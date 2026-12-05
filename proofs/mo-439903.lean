import OMAStatements.S_mo_439903
import Mathlib

open MeasureTheory OMA.S_mo_439903

theorem OMA.solution : type_of% @OMA.S_mo_439903.main := by
  constructor
  · intro Ω m m₀ μ _ _ f g hf _ hfg
    exact (condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_condExp (m := m) (μ := μ) (f := g)) hfg hf).symm
  · intro X Y p S T
    ext x
    change ((∃ y, p y = p x ∧ y ∈ S) ∧ (∃ z, p z = p x ∧ z ∈ T)) ↔
      (∃ y, p y = p x ∧ y ∈ S ∧ ∃ z, p z = p y ∧ z ∈ T)
    constructor
    · rintro ⟨⟨y, hy, hyS⟩, ⟨z, hz, hzT⟩⟩
      exact ⟨y, hy, hyS, z, hz.trans hy.symm, hzT⟩
    · rintro ⟨y, hy, hyS, z, hz, hzT⟩
      exact ⟨⟨y, hy, hyS⟩, ⟨z, hz.trans hy, hzT⟩⟩
