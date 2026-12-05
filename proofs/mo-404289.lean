import OMAStatements.S_mo_404289
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι m0 _ μ _ X ℱ hX hm
  have hadapt := hm.1
  have hle : ∀ i, Filtration.natural X hX i ≤ ℱ i := by
    intro i
    refine iSup₂_le fun j hji => ?_
    exact (measurable_iff_comap_le.1 (hadapt j).measurable).trans (ℱ.mono hji)
  refine ⟨Filtration.stronglyAdapted_natural hX, fun i j hij => ?_⟩
  have h1 : μ[μ[X j | ℱ i] | Filtration.natural X hX i] =ᵐ[μ] μ[X j | Filtration.natural X hX i] :=
    condExp_condExp_of_le (hle i) (ℱ.le i)
  have h2 : μ[μ[X j | ℱ i] | Filtration.natural X hX i] =ᵐ[μ] μ[X i | Filtration.natural X hX i] :=
    condExp_congr_ae (hm.2 i j hij)
  have h3 : μ[X i | Filtration.natural X hX i] = X i :=
    condExp_of_stronglyMeasurable ((Filtration.natural X hX).le i)
      (Filtration.stronglyAdapted_natural hX i) (hm.integrable i)
  rw [← h3]
  exact h1.symm.trans h2
