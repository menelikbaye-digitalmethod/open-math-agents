import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1

-- Credit: @Oceanswave

/-!
Proves `Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H1`: establishes complex-conjugation
invariance of `Mandelbrot.mandelbrotSet` and `frontier Mandelbrot.mandelbrotSet`, uses
`LinearIsometryEquiv.measurePreserving Complex.conjLIE` to bound the full boundary measure by
twice the upper-half boundary measure, and bounds the upper-half measure by `π / (m + 1)` for all
`m : ℕ` via `Complex.volume_closedBall` and `MeasureTheory.measure_iUnion_fintype_le`.
-/

open MeasureTheory

private lemma iter_conj_eq (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ 2 + Complex.conjLIE c)^[k] 0 =
      Complex.conjLIE ((fun z : ℂ => z ^ 2 + c)^[k] 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [Complex.conjLIE_apply, map_add, map_pow]

private lemma conj_preimage_mandelbrot :
    Complex.conjLIE ⁻¹' Mandelbrot.mandelbrotSet = Mandelbrot.mandelbrotSet := by
  ext c
  simp only [Set.mem_preimage, Mandelbrot.mandelbrotSet_eq, Set.mem_ofPred_eq]
  constructor
  · intro h k
    have hk := h k
    rw [iter_conj_eq, Complex.conjLIE.norm_map] at hk
    exact hk
  · intro h k
    rw [iter_conj_eq, Complex.conjLIE.norm_map]
    exact h k

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1.H1 := by
  intro h2
  set F : Set ℂ := frontier Mandelbrot.mandelbrotSet
  set U : Set ℂ := F ∩ {c : ℂ | 0 ≤ c.im}
  set L : Set ℂ := F ∩ {c : ℂ | c.im ≤ 0}
  have hU_le : ∀ m : ℕ, volume U ≤ ENNReal.ofReal (Real.pi / ((m : ℝ) + 1)) := by
    intro m
    obtain ⟨N, z, r, hr_nn, hcov, hsum⟩ := h2 m
    calc volume U
        ≤ volume (⋃ i : Fin N, Metric.closedBall (z i) (r i)) := measure_mono hcov
      _ ≤ ∑ i : Fin N, volume (Metric.closedBall (z i) (r i)) :=
          measure_iUnion_fintype_le volume (fun i => Metric.closedBall (z i) (r i))
      _ = ∑ i : Fin N, ENNReal.ofReal (r i ^ 2) * ENNReal.ofReal Real.pi := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.volume_closedBall, ENNReal.ofReal_pow (hr_nn i) 2,
            ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
      _ = (∑ i : Fin N, ENNReal.ofReal (r i ^ 2)) * ENNReal.ofReal Real.pi :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (∑ i : Fin N, r i ^ 2) * ENNReal.ofReal Real.pi := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (r i))]
      _ = ENNReal.ofReal ((∑ i : Fin N, r i ^ 2) * Real.pi) := by
          rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg (r i))]
      _ ≤ ENNReal.ofReal (Real.pi / ((m : ℝ) + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← one_div_mul_eq_div]
          exact mul_le_mul_of_nonneg_right hsum Real.pi_pos.le
  have hU_top : volume U ≠ ⊤ := by
    have h0 := hU_le 0
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0
  have hU_zero : volume U = 0 := by
    set v : ℝ := (volume U).toReal
    have hv_eq : ENNReal.ofReal v = volume U := ENNReal.ofReal_toReal hU_top
    have hv_nn : 0 ≤ v := ENNReal.toReal_nonneg
    have hv_le : ∀ m : ℕ, v ≤ Real.pi / ((m : ℝ) + 1) := by
      intro m
      have hm := hU_le m
      rw [← hv_eq] at hm
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
    have hv0 : v = 0 := by
      by_contra hne
      have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hv_pos Real.pi_pos)
      have h1 : 1 / ((m : ℝ) + 1) * Real.pi < v := (lt_div_iff₀ Real.pi_pos).mp hm
      have hmul : Real.pi / ((m : ℝ) + 1) < v := by
        linarith [show Real.pi / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) * Real.pi by ring]
      linarith [hv_le m]
    rw [← hv_eq, hv0, ENNReal.ofReal_zero]
  have hfr_conj : Complex.conjLIE ⁻¹' F = F := by
    have hpre' : Complex.conjLIE.toHomeomorph ⁻¹' Mandelbrot.mandelbrotSet =
        Mandelbrot.mandelbrotSet := conj_preimage_mandelbrot
    change Complex.conjLIE.toHomeomorph ⁻¹' frontier Mandelbrot.mandelbrotSet = F
    rw [Complex.conjLIE.toHomeomorph.preimage_frontier, hpre']
  have hL_sub : L ⊆ Complex.conjLIE ⁻¹' U := by
    rintro c ⟨hcF, hc_im⟩
    refine ⟨?_, ?_⟩
    · change c ∈ Complex.conjLIE ⁻¹' F
      rw [hfr_conj]
      exact hcF
    · show 0 ≤ (Complex.conjLIE c).im
      rw [Complex.conjLIE_apply, Complex.conj_im]
      have hc_im' : c.im ≤ 0 := hc_im
      linarith
  have hU_meas : MeasurableSet U :=
    (isClosed_frontier.inter (isClosed_le continuous_const Complex.continuous_im)).measurableSet
  have hL_zero : volume L = 0 := by
    have hle : volume L ≤ volume U := by
      calc volume L ≤ volume (Complex.conjLIE ⁻¹' U) := measure_mono hL_sub
        _ = volume U :=
            (LinearIsometryEquiv.measurePreserving Complex.conjLIE).measure_preimage
              hU_meas.nullMeasurableSet
    exact le_antisymm (hle.trans_eq hU_zero) zero_le
  have hF_sub : F ⊆ U ∪ L := by
    intro c hcF
    rcases le_total 0 c.im with h | h
    · exact Or.inl ⟨hcF, h⟩
    · exact Or.inr ⟨hcF, h⟩
  have hF_le : volume F ≤ 0 := by
    calc volume F ≤ volume (U ∪ L) := measure_mono hF_sub
      _ ≤ volume U + volume L := measure_union_le U L
      _ = 0 := by rw [hU_zero, hL_zero, add_zero]
  exact le_antisymm hF_le zero_le
