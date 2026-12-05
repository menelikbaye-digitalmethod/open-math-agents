import OMAStatements.S_mo_277912
import Mathlib

open OMA.S_mo_277912 in
theorem OMA.solution : type_of% @OMA.S_mo_277912.main := by
  classical
  intro n r A hA hdet
  have hb : blockDet A = A.det := by
    unfold blockDet
    rw [Matrix.det_apply]
    refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hσ
      obtain ⟨k, hk⟩ := not_forall.mp hσ
      have : ∏ k, A (σ k) k = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (hA _ _ hk)
      rw [this, smul_zero]
    · intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have key : ∀ i j, ‖A.adjugate i j‖ ≤ cofactorBound A i j := by
    intro i j
    unfold cofactorBound
    rw [Matrix.adjugate_apply, Matrix.det_apply, Finset.sum_filter]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    have hn : ∀ x : ℂ, ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by
      intro x
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hn]
    split_ifs with hm
    · have hi : σ i = j := by
        have h1 := hm (σ.symm j)
        rw [if_pos (σ.apply_symm_apply j)] at h1
        rw [← h1, σ.apply_symm_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : A.updateRow j (Pi.single i 1) (σ i) i = 1 := by
        rw [hi, Matrix.updateRow_self, Pi.single_eq_same]
      rw [h0, one_mul, norm_prod]
      apply le_of_eq
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : σ k ≠ j := by
        intro h
        exact (Finset.mem_erase.mp hk).1 (σ.injective (h.trans hi.symm))
      rw [Matrix.updateRow_ne hk']
    · obtain ⟨k, hk⟩ := not_forall.mp hm
      have : ∏ k, A.updateRow j (Pi.single i 1) (σ k) k = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        by_cases h : σ k = j
        · rw [if_pos h] at hk
          rw [h, Matrix.updateRow_self, Pi.single_eq_of_ne hk]
        · rw [if_neg h] at hk
          rw [Matrix.updateRow_ne h]
          exact hA _ _ hk
      rw [this, norm_zero]
  unfold frobeniusNorm
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [hb, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (key i j) (norm_nonneg _)
