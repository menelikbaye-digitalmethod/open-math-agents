-- Credit: @zhibuzhibu
import OMAStatements.S_mo_470322

namespace OMA.Work

open OMA.S_mo_470322

def generator : FreeAlgebra ℚ Unit := FreeAlgebra.ι ℚ ()

lemma generator_degree_one :
    generator ∈ words ℚ Unit (· = 1) := by
  unfold words
  apply Submodule.subset_span
  refine ⟨[()], rfl, ?_⟩
  simp [generator]

lemma generator_ne_zero : generator ≠ 0 := by
  intro h
  apply (one_ne_zero : (1 : ℚ) ≠ 0)
  simpa only [generator, FreeAlgebra.lift_ι_apply, map_zero] using
    congrArg (FreeAlgebra.lift ℚ (fun _ : Unit => (1 : ℚ))) h

lemma initial_contains_generator :
    generator ∈ gradedRelations ℚ Unit
      (TwoSidedIdeal.span (Set.range
        (fun _ : Unit => (0 : FreeAlgebra ℚ Unit) + generator))) := by
  unfold gradedRelations
  apply TwoSidedIdeal.subset_span
  refine ⟨1, generator_degree_one, 0, Submodule.zero_mem _, ?_⟩
  have hgen : (0 : FreeAlgebra ℚ Unit) + generator ∈
      TwoSidedIdeal.span (Set.range
        (fun _ : Unit => (0 : FreeAlgebra ℚ Unit) + generator)) :=
    TwoSidedIdeal.subset_span ⟨(), rfl⟩
  simpa only [sub_zero, zero_add] using hgen

lemma quadratic_span_eq_bot :
    TwoSidedIdeal.span (Set.range (fun _ : Unit => (0 : FreeAlgebra ℚ Unit))) =
      (⊥ : TwoSidedIdeal (FreeAlgebra ℚ Unit)) := by
  apply le_antisymm ?_ bot_le
  apply TwoSidedIdeal.span_le.mpr
  rintro a ⟨t, rfl⟩
  exact TwoSidedIdeal.zero_mem _

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470322.main) := by
  intro h
  have heq := h ℚ Unit Unit
    (fun _ => OMA.Work.generator)
    (fun _ => (0 : FreeAlgebra ℚ Unit))
    (fun _ => OMA.Work.generator_degree_one)
    (fun _ => Submodule.zero_mem _)
  have hmem := OMA.Work.initial_contains_generator
  rw [heq, OMA.Work.quadratic_span_eq_bot] at hmem
  exact OMA.Work.generator_ne_zero (by simpa using hmem)
