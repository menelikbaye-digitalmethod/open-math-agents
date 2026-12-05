import OMAStatements.S_mo_255706
import Mathlib

open OMA.S_mo_255706

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255706.main := by
  intro Ω ι E m _ _ _ _ _ _ μ _ X Y hx hy hi
  dsimp only
  have hc (t : ι) : μ[X t | Filtration.natural X hx t] = X t :=
    condExp_of_stronglyMeasurable ((Filtration.natural X hx).le t)
      (Filtration.stronglyAdapted_natural hx t) (hi t)
  simp only [hc]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨fun t => ((Filtration.stronglyAdapted_natural hy t).mono (h t)).measurable,he⟩
  · rintro ⟨ha,he⟩
    refine ⟨?_,he⟩
    intro t
    exact iSup₂_le fun j hj =>
      (measurable_iff_comap_le.mp (ha j)).trans ((Filtration.natural X hx).mono hj)
