import OMAStatements.S_mo_405409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405409.main := by
  intro n A _
  refine ⟨?_, ?_⟩
  · intro hodd hperm
    have hdiff : A.det - A.permanent =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) - 1) * ∏ i, A (σ i) i := by
      rw [Matrix.det_apply, Matrix.permanent, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Int.cast_id]
      ring
    rw [hperm, sub_zero] at hdiff
    have heven : Even A.det := by
      rw [hdiff]
      refine Finset.even_sum _ fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h]; simp
      · rw [h]
        exact (show Even ((((-1 : ℤˣ) : ℤ)) - 1) by decide).mul_right _
    exact (Int.not_even_iff_odd.2 hodd) heven
  · intro h
    rw [Matrix.permanent] at h ⊢
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ =>
      Finset.prod_nonneg fun i _ => abs_nonneg (A (σ i) i))).1 h
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have := h0 σ hσ
    simp only [Matrix.of_apply] at this
    rw [← Finset.abs_prod] at this
    exact abs_eq_zero.1 this
