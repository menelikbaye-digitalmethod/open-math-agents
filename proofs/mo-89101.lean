import OMAStatements.S_mo_89101
import Mathlib

open OMA.S_mo_89101

private theorem boundary_range {R : Type*} [Ring R] (T : Term R) :
    (boundary T).range = T.cycles := by
  classical
  let f : (T.cycles →₀ R) →ₗ[R] T.cycles := Finsupp.linearCombination R id
  have hf : Function.Surjective f := by
    intro x
    refine ⟨Finsupp.single x 1, ?_⟩
    simp [f]
  have hcomp : T.cycles.subtype.comp f = boundary T := by
    ext x
    simp [boundary, f]
  ext x
  change (∃ y, boundary T y = x) ↔ x ∈ T.cycles
  rw [← hcomp]
  constructor
  · rintro ⟨y, rfl⟩
    exact (f y).property
  · intro hx
    obtain ⟨y, hy⟩ := hf ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_89101.main := by
  intro R _ I
  refine ⟨?_, Submodule.mkQ_surjective I, ?_, ?_⟩
  · intro n
    cases n with
    | zero => change Module.Free R R; infer_instance
    | succ n => change Module.Free R ((term I n).cycles →₀ R); infer_instance
  · rw [Submodule.ker_mkQ]
    exact boundary_range (start I)
  · intro n
    exact boundary_range (term I (n + 1))
