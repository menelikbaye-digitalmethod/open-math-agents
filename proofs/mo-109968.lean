import OMAStatements.S_mo_109968

open Polynomial OMA.S_mo_109968

private lemma splits_iff_test : ∀ (n : ℕ) (p : ℚ[X]), p.natDegree = n →
    (p.Splits ↔ coefficientTest n p)
  | 0, p, hdeg => ⟨fun _ => hdeg, fun _ => Splits.of_natDegree_le_one (by omega)⟩
  | n + 1, p, hdeg => by
    constructor
    · intro hs
      have hp0 : p ≠ 0 := fun h => by simp [h] at hdeg
      obtain ⟨r, hr_cand, hr_eval⟩ : ∃ r : ℚ, candidate p r ∧ p.eval r = 0 := by
        by_cases hc : p.coeff 0 = 0
        · exact ⟨0, by simp [candidate, hc], by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hc⟩
        · obtain ⟨r, hr⟩ := hs.exists_eval_eq_zero (by
            rw [degree_eq_natDegree hp0, hdeg]
            exact_mod_cast Nat.succ_ne_zero n)
          refine ⟨r, ?_, hr⟩
          simp only [candidate, hc, ↓reduceIte]
          have haeval : aeval r (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p) = 0 :=
            IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) p (by simpa using hr)
          refine ⟨IsFractionRing.num ℤ r, IsFractionRing.den ℤ r, num_dvd_of_is_root haeval,
            den_dvd_of_is_root haeval, mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den ℤ r).2, ?_⟩
          simpa using (IsFractionRing.mk'_num_den' ℤ r).symm
      have hfac : (X - C r) * (p /ₘ (X - C r)) = p :=
        mul_divByMonic_eq_iff_isRoot.mpr hr_eval
      have hqdeg : (p /ₘ (X - C r)).natDegree = n := by
        have := natDegree_divByMonic p (monic_X_sub_C r)
        simp only [natDegree_X_sub_C] at this; omega
      have hqsplit : (p /ₘ (X - C r)).Splits :=
        hs.of_dvd hp0 ⟨X - C r, by rw [mul_comm, hfac]⟩
      exact ⟨r, hr_cand, hr_eval, (splits_iff_test n _ hqdeg).mp hqsplit⟩
    · rintro ⟨r, _, hr_eval, hrec⟩
      have hfac : (X - C r) * (p /ₘ (X - C r)) = p :=
        mul_divByMonic_eq_iff_isRoot.mpr hr_eval
      have hqdeg : (p /ₘ (X - C r)).natDegree = n := by
        have := natDegree_divByMonic p (monic_X_sub_C r)
        simp only [natDegree_X_sub_C] at this; omega
      rw [← hfac]
      exact (Splits.X_sub_C r).mul ((splits_iff_test n _ hqdeg).mpr hrec)

theorem OMA.solution : type_of% @OMA.S_mo_109968.main :=
  fun p => splits_iff_test p.natDegree p rfl
