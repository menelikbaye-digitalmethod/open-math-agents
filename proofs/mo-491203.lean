import OMAStatements.S_mo_491203

namespace OMA.P_mo_491203

open Complex

/-- The counterexample `(s - 1) * exp (-1 / (s - 1))`; it takes the value `0` at `s = 1`. -/
noncomputable def cA (s : ℂ) : ℂ := (s - 1) * Complex.exp (-(s - 1)⁻¹)

/-- The sample points `1 / (n π)`. -/
noncomputable def tt (n : ℕ) : ℝ := 1 / (n * Real.pi)

theorem cA_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ cA s := by
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  unfold cA
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  exact h1.mul ((h1.inv h).neg.cexp)

theorem cA_norm_le {s : ℂ} (hs : 1 ≤ s.re) : ‖cA s‖ ≤ ‖s - 1‖ := by
  unfold cA
  rw [norm_mul, Complex.norm_exp]
  have h1 : (-(s - 1)⁻¹).re ≤ 0 := by
    rw [Complex.neg_re, Complex.inv_re]
    have : 0 ≤ (s - 1).re / Complex.normSq (s - 1) :=
      div_nonneg (by simpa using hs) (Complex.normSq_nonneg _)
    linarith
  have h2 : Real.exp (-(s - 1)⁻¹).re ≤ 1 := Real.exp_le_one_iff.mpr h1
  calc ‖s - 1‖ * Real.exp (-(s - 1)⁻¹).re ≤ ‖s - 1‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖s - 1‖ := mul_one _

theorem cA_continuousOn : ContinuousOn cA {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  by_cases h : s = 1
  · subst h
    have h0 : cA 1 = 0 := by simp [cA]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun s : ℂ => ‖s - 1‖) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s hs => cA_norm_le hs
    · have : Filter.Tendsto (fun s : ℂ => ‖s - 1‖) (nhds 1) (nhds 0) := by
        have hc : Continuous (fun s : ℂ => ‖s - 1‖) := by fun_prop
        simpa using hc.tendsto 1
      exact this.mono_left nhdsWithin_le_nhds
  · exact (cA_differentiableAt h).continuousAt.continuousWithinAt

theorem cA_tt (n : ℕ) (hn : 0 < n) :
    cA (1 + (tt n : ℂ) * I) = (-1) ^ n * ((tt n : ℂ) * I) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hx : -((tt n : ℂ) * I)⁻¹ = (n : ℂ) * (Real.pi * I) := by
    unfold tt
    push_cast
    rw [mul_inv, Complex.inv_I]
    field_simp
  unfold cA
  rw [add_sub_cancel_left, hx, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  ring

theorem tt_nonneg (n : ℕ) : 0 ≤ tt n := by unfold tt; positivity

theorem tt_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : tt n ≤ tt m := by
  unfold tt
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast h
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem tt_le_one {n : ℕ} (hn : 0 < n) : tt n ≤ 1 := by
  unfold tt
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_one (by positivity)]
  nlinarith [Real.pi_gt_three]

theorem tt_gap {N m : ℕ} (hN : 0 < N) (h : N ≤ m) :
    tt (2 * m) - tt (2 * m + 1) ≤ 1 / (4 * (N : ℝ) ^ 2) := by
  unfold tt
  push_cast
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : (N : ℝ) ≤ m := by exact_mod_cast h
  have hmr : (0 : ℝ) < m := lt_of_lt_of_le hNr hM
  have e : 1 / (2 * (m : ℝ) * Real.pi) - 1 / ((2 * m + 1) * Real.pi)
      = 1 / (Real.pi * (2 * m) * (2 * m + 1)) := by
    field_simp
    ring
  rw [e]
  apply one_div_le_one_div_of_le (by positivity)
  have hX : (0 : ℝ) < 2 * m * (2 * m + 1) := by positivity
  have h1 : 4 * (N : ℝ) ^ 2 ≤ 2 * m * (2 * m + 1) := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) hX]

theorem dist_cA (m : ℕ) (hm : 0 < m) :
    dist (cA (1 + (tt (2 * m + 1) : ℂ) * I)) (cA (1 + (tt (2 * m) : ℂ) * I))
      = tt (2 * m + 1) + tt (2 * m) := by
  rw [cA_tt _ (by omega), cA_tt _ (by omega), Complex.dist_eq]
  have e1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  have e2 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; simp
  rw [e1, e2]
  have e3 : (-1 : ℂ) * ((tt (2 * m + 1) : ℂ) * I) - 1 * ((tt (2 * m) : ℂ) * I)
      = ((-(tt (2 * m + 1) + tt (2 * m)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg]
  linarith [tt_nonneg (2 * m + 1), tt_nonneg (2 * m)]

end OMA.P_mo_491203

open OMA.P_mo_491203 Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491203.main) := by
  intro h
  have hac := h cA
    (fun s hs => (cA_differentiableAt (by rintro rfl; simp at hs)).differentiableWithinAt)
    cA_continuousOn 0 1 zero_le_one
  rw [absolutelyContinuousOnInterval_iff] at hac
  obtain ⟨δ, hδ, H⟩ := hac (1 / (4 * Real.pi)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNr : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hNr
  have hlt := H (N, fun j => (tt (2 * (N + j) + 1), tt (2 * (N + j)))) ?_ ?_
  · simp only at hlt
    have hge : ∀ j ∈ Finset.range N, 1 / (2 * N * Real.pi) ≤
        dist (cA (1 + (tt (2 * (N + j) + 1) : ℂ) * I))
          (cA (1 + (tt (2 * (N + j)) : ℂ) * I)) := by
      intro j hj
      rw [dist_cA _ (by omega)]
      have hj' : j < N := Finset.mem_range.mp hj
      have h1 : tt (4 * N) ≤ tt (2 * (N + j) + 1) := tt_anti (by omega) (by omega)
      have h2 : tt (4 * N) ≤ tt (2 * (N + j)) := tt_anti (by omega) (by omega)
      have h3 : 1 / (2 * N * Real.pi) = tt (4 * N) + tt (4 * N) := by
        unfold tt
        push_cast
        field_simp
        ring
      linarith
    have hsum := Finset.card_nsmul_le_sum _ _ _ hge
    rw [Finset.card_range, nsmul_eq_mul] at hsum
    have h4 : (N : ℝ) * (1 / (2 * N * Real.pi)) = 1 / (2 * Real.pi) := by field_simp
    have h5 : 1 / (4 * Real.pi) < 1 / (2 * Real.pi) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [Real.pi_pos]
    linarith
  · constructor
    · intro i hi
      simp only [Set.uIcc_of_le zero_le_one, Set.mem_Icc]
      exact ⟨⟨tt_nonneg _, tt_le_one (by omega)⟩, ⟨tt_nonneg _, tt_le_one (by omega)⟩⟩
    · intro i hi j hj hij
      simp only [Function.onFun]
      rw [Set.uIoc_of_le (tt_anti (by omega) (by omega)),
        Set.uIoc_of_le (tt_anti (by omega) (by omega)), Set.disjoint_left]
      rintro x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · have := tt_anti (m := 2 * (N + i) + 1) (n := 2 * (N + j)) (by omega) (by omega)
        linarith
      · have := tt_anti (m := 2 * (N + j) + 1) (n := 2 * (N + i)) (by omega) (by omega)
        linarith
  · simp only
    have hle : ∀ j ∈ Finset.range N,
        dist (tt (2 * (N + j) + 1)) (tt (2 * (N + j))) ≤ 1 / (4 * (N : ℝ) ^ 2) := by
      intro j hj
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (tt_anti (by omega) (by omega)))]
      exact tt_gap hNpos (by omega)
    have hsum := Finset.sum_le_card_nsmul _ _ _ hle
    rw [Finset.card_range, nsmul_eq_mul] at hsum
    have h4 : (N : ℝ) * (1 / (4 * (N : ℝ) ^ 2)) = 1 / (4 * N) := by
      field_simp
    have h5 : 1 / (4 * (N : ℝ)) ≤ 1 / N :=
      one_div_le_one_div_of_le hNr (by linarith)
    have h6 : 1 / (N : ℝ) < δ := (one_div_lt hδ hNr).mp hN
    linarith
