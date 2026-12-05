import OMAStatements.S_mo_454429
import Mathlib
open Cardinal
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454429.main) := by
  rintro ⟨C, ⟨e⟩⟩
  have hr := ((Polynomial.basisMonomials ℂ).map e).mk_eq_rank
  simp only [Cardinal.mk_nat, Cardinal.lift_id] at hr
  cases finite_or_infinite C with
  | inl h =>
    letI := Fintype.ofFinite C
    exact (ne_of_gt (Module.rank_lt_aleph0 ℂ (C → ℂ))) hr
  | inr h =>
    rw [rank_fun_infinite] at hr
    have hi : Function.Injective (fun z : ℂ => fun _ : C => z) := by intro a b hab; exact congrFun hab (Classical.arbitrary C)
    have hc := Cardinal.mk_le_of_injective hi
    rw [Cardinal.mk_complex, ← hr] at hc
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hc
