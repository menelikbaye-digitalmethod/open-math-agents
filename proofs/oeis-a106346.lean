import OMAStatements.S_oeis_a106346

-- Problem: A106346: Inverse of number triangle A106344.
-- Upstream: formal-conjectures statements/oeis-a106346.lean:0 (declaration OMA.S_oeis_a106346.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: the block M of A106344 is lower triangular with ones on the diagonal, so it is
-- invertible. Let e(j) = 1 if j + 1 is a power of 2, else 0. By Lucas, binomial(2^m - 1, r)
-- is odd for r < 2^m, and T(i, j) = 0 unless j <= i <= 2j; so in row i the only j with e(j) = 1
-- and T(i, j) = 1 is j = 2^m - 1 with 2^m <= i + 1 < 2^(m+1). Hence M e = 1, M^-1 1 = e, and the
-- row sums of the inverse are e.

open OMA.S_oeis_a106346 in
theorem OMA.solution : type_of% @OMA.S_oeis_a106346.main := by
  classical
  have hodd : ∀ m r, r < 2 ^ m → (2 ^ m - 1).choose r % 2 = 1 := by
    intro m
    induction m with
    | zero => intro r hr; simp [Nat.lt_one_iff.1 hr]
    | succ m ih =>
      intro r hr
      have := Nat.two_pow_pos m
      rw [pow_succ] at hr ⊢
      show _ ≡ 1 [MOD 2]
      refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
      rw [show (2 ^ m * 2 - 1) % 2 = 1 by omega, show (2 ^ m * 2 - 1) / 2 = 2 ^ m - 1 by omega]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [Nat.ModEq, h, ih (r / 2) (by omega)]
  intro n
  have hu : IsUnit (block n).det := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j h => by simp [block, T, not_le.2 (show i < j from h)]]
    simp [block, T]
  have hM : (block n).mulVec (fun j => if ∃ m, j.val + 1 = 2 ^ m then 1 else 0) = 1 := by
    funext i
    obtain ⟨m, h1, h2⟩ : ∃ m, 2 ^ m ≤ i.val + 1 ∧ i.val + 1 < 2 ^ m * 2 :=
      ⟨_, Nat.pow_log_le_self 2 i.val.succ_ne_zero, pow_succ 2 _ ▸ Nat.lt_pow_succ_log_self one_lt_two _⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply]
    rw [Fintype.sum_eq_single ⟨2 ^ m - 1, by omega⟩]
    · simp [block, T, hodd m (i.val - (2 ^ m - 1)) (by omega)]
      rw [if_pos ⟨m, by omega⟩, if_pos (Fin.mk_le_of_le_val (by omega))]
    · rintro j hj
      simp only [block, Matrix.of_apply, T, mul_ite, mul_one, mul_zero]
      split_ifs with h3 h4 <;> try rfl
      obtain ⟨k, hk⟩ := h3
      rw [Nat.choose_eq_zero_of_lt]
      · rfl
      by_contra
      have := (Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt (show i.val + 1 < 2 ^ (k + 1) by rw [pow_succ]; omega))
      have := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((show 2 ^ k ≤ i.val + 1 by omega).trans_lt (pow_succ 2 m ▸ h2))
      exact hj (Fin.ext (show j.val = 2 ^ m - 1 by rw [show m = k by omega]; omega))
  have := congrFun (congrArg (block n)⁻¹.mulVec hM) (Fin.last n)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at this
  rw [Finset.sum_range]
  simp only [S, Fin.is_le, dif_pos]
  simp_all [Matrix.mulVec, dotProduct, A036987]
