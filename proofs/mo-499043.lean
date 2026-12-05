import OMAStatements.S_mo_499043

open OMA.S_mo_499043

theorem OMA.solution : type_of% @OMA.S_mo_499043.main := by
  intro n m r a b index j β hβ hmultiple hzero
  let τ : ℂ := 2 * Real.pi * Complex.I / β
  let v : Fin n → ℂ := Pi.single j τ
  have hvj : v j = τ := by simp [v]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτ : τ ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hβ
  have ht : β * τ = 2 * Real.pi * Complex.I := by
    dsimp [τ]
    field_simp
  have hperiod (i : Fin m) : Function.Periodic (exponentialSum a b index i) v := by
    intro z
    unfold exponentialSum
    apply Finset.sum_congr rfl
    intro q _
    have hexp : Complex.exp (b i q * v (index i q)) = 1 := by
      by_cases h : index i q = j
      · obtain ⟨k, hk⟩ := hmultiple i q h
        rw [h, hvj, hk, mul_assoc, ht, Complex.exp_int_mul_two_pi_mul_I]
      · simp [v, Pi.single_apply, h]
    simp [Pi.add_apply, mul_add, Complex.exp_add, hexp]
  refine ⟨v, ?_, hperiod, ?_, ?_⟩
  · intro h
    exact hτ (by simpa [hvj] using congrFun h j)
  · intro k l h
    have hcoord : (k : ℂ) * τ = (l : ℂ) * τ := by
      simpa only [Pi.smul_apply, hvj, zsmul_eq_mul] using congrFun h j
    exact_mod_cast mul_right_cancel₀ hτ hcoord
  · intro k i
    rw [(hperiod i).zsmul_eq, hzero]
