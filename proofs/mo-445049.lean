import OMAStatements.S_mo_445049

open OMA.S_mo_445049

open scoped NNReal ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445049.main) := by
  classical
  intro uniform
  suffices unbounded : ∀ δ : ℝ, 0 < δ → ∀ B : ℝ≥0, ¬ boundsGap δ B by
    obtain ⟨B, hb⟩ := uniform 1 zero_lt_one
    exact unbounded 1 zero_lt_one B hb
  intro δ hδ B bound
  let t := min δ 1 / 2
  have ht : 0 < t := half_pos (lt_min hδ zero_lt_one)
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right δ (1 : ℝ)]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ (1 : ℝ)]
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp ((B : ℝ) / t) + 1)
  have hn0 : (0 : ℝ) < n := by linarith [Real.exp_pos (B / t)]
  have hlog : (B : ℝ) < t * Real.log n := by
    have := (Real.lt_log_iff_exp_lt hn0).2 (show Real.exp ((B : ℝ) / t) < n by linarith)
    exact (div_lt_iff₀ ht).mp this |> fun h => by linarith
  let X := Option (Fin n)
  let p : X → ℝ := fun x => x.elim 1 (fun _ => 0)
  let q : X → ℝ := fun x => x.elim (1 - t) (fun _ => t / n)
  let K : X → X → ℝ := fun x y => if x = y then 1 else 0
  have hmass : (n : ℝ) * (t / n) = t := by field_simp
  have hbound : mutualInformation q K ≤ mutualInformation p K + B := by
    apply bound X X p q K
    · exact ⟨fun x => by cases x <;> simp [p],
        by simpa [p, X, Fintype.sum_option] using hasSum_fintype p⟩
    · refine ⟨fun x => ?_, ?_⟩
      · cases x with
        | none => exact sub_nonneg.mpr ht1.le
        | some a => exact (div_pos ht hn0).le
      · simpa [q, X, Fintype.sum_option, nsmul_eq_mul, hmass] using hasSum_fintype q
    · intro x
      have hsum : (∑ y : X, K x y) = 1 := Fintype.sum_ite_eq x (fun _ => (1 : ℝ))
      exact ⟨fun y => by dsimp [K]; split <;> norm_num, hsum ▸ hasSum_fintype (K x)⟩
    · simpa [tsum_fintype, X, Fintype.sum_option, p, q, abs_of_pos ht,
        abs_of_pos (div_pos ht hn0), nsmul_eq_mul, hmass] using htδ
  have identity (w : X → ℝ) :
        (∑' z, informationTerm w K z) = ∑ x, Real.negMulLog (w x) := by
      have hout (y : X) : output w K y = w y := by
        simp only [output, tsum_fintype, K, mul_ite, mul_one, mul_zero]
        exact Fintype.sum_ite_eq' y w
      rw [tsum_fintype, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ y : X, if x = y then Real.negMulLog (w x) else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : x = y
          · subst y; simp [informationTerm, hout, K, Real.negMulLog] <;> ring
          · simp [informationTerm, K, h]
        _ = _ := Fintype.sum_ite_eq x (fun _ => Real.negMulLog (w x))
  rw [mutualInformation, mutualInformation, if_pos (hasSum_fintype _).summable,
    if_pos (hasSum_fintype _).summable, identity q, identity p] at hbound
  simp only [X, Fintype.sum_option, p, q, Option.elim, Real.negMulLog_one,
    Real.negMulLog_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_zero, zero_add] at hbound
  have hterm : (n : ℝ) * Real.negMulLog (t / n) =
      Real.negMulLog t + t * Real.log n := by
    simp only [Real.negMulLog_def, Real.log_div ht.ne' hn0.ne']
    field_simp
    <;> ring
  rw [hterm] at hbound
  have hreal : Real.negMulLog (1 - t) + (Real.negMulLog t + t * Real.log n) ≤ (B : ℝ) := (ENNReal.ofReal_le_ofReal_iff B.2).mp
    (show ENNReal.ofReal _ ≤ ENNReal.ofReal (B : ℝ) from by simpa using hbound)
  linarith [Real.negMulLog_nonneg ht.le ht1.le,
    Real.negMulLog_nonneg (show 0 ≤ 1 - t by linarith) (show 1 - t ≤ 1 by linarith)]
