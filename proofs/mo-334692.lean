import OMAStatements.S_mo_334692

open MeasureTheory Set OMA.S_mo_334692

private noncomputable def lap (x t : ℝ) := Real.exp (-x*t) * trigammaKernel t

private theorem kernel_bounds {t : ℝ} (ht : 0 < t) :
    0 < trigammaKernel t ∧ trigammaKernel t ≤ 1 := by
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hu := mul_lt_mul_of_pos_right (Real.add_one_lt_exp ht.ne') he
  have hl := Real.add_one_le_exp (-t)
  have hd : 0 < (1-Real.exp (-t))^2 := sq_pos_of_pos (sub_pos.mpr h1)
  unfold trigammaKernel
  constructor
  · exact div_pos (by linarith) hd
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hl)]

private theorem lap_int {x : ℝ} (hx : 0 < x) :
    IntegrableOn (lap x) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).mono'
  · unfold lap trigammaKernel
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have h := kernel_bounds ht
    simp only [lap, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) h.1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h.2

private theorem lap_nonneg {x : ℝ} : 0 ≤ ∫ t in Ioi (0:ℝ), lap x t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  exact mul_nonneg (Real.exp_pos _).le (kernel_bounds ht).1.le

private theorem tri_pos {x : ℝ} (hx : 0 < x) : 0 < trigamma x := by
  apply div_pos _ hx
  change 0 < 1 + ∫ t in Ioi (0:ℝ), lap x t
  linarith [lap_nonneg (x := x)]

private theorem scaled_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y * trigamma y < x * trigamma x := by
  have hy := hx.trans hxy
  have hlt (t : ℝ) (ht : 0 < t) : lap y t < lap x t :=
    mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith)) (kernel_bounds ht).1
  have hi : 0 < ∫ t in Ioi (0:ℝ), lap x t - lap y t := by
    apply (integral_pos_iff_support_of_nonneg_ae _ ((lap_int hx).sub (lap_int hy))).2
    · have incl : Ioi (0:ℝ) ⊆ Function.support (lap x - lap y) :=
        fun t ht => (sub_pos.mpr (hlt t ht)).ne'
      rw [Measure.restrict_apply' measurableSet_Ioi]
      rw [inter_eq_right.mpr incl, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      exact sub_nonneg.mpr (hlt t ht).le
  rw [integral_sub (lap_int hx) (lap_int hy)] at hi
  change y*((1+∫ t in Ioi (0:ℝ), lap y t)/y) < x*((1+∫ t in Ioi (0:ℝ), lap x t)/x)
  field_simp
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_334692.main := by
  classical
  intro k N α γ φ _ hγ _ _
  let S := ∑ i, γ i
  let R := fun i => α i + ∑ n, φ n i - γ i
  have hS : 0 < S := Finset.sum_pos (fun i _ => hγ i) Finset.univ_nonempty
  refine ⟨tri_pos hS, ?_⟩
  change (∀ i, trigamma (γ i) * R i - trigamma S * ∑ j, R j = 0) ↔ _
  constructor
  · intro stat
    by_cases hk : k = 0
    · exact Or.inl hk
    right
    haveI : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hi (i : Fin (k+1)) : γ i < S := by
      obtain ⟨j, hj⟩ := exists_ne i
      exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j)
        (hγ j) (fun e _ _ => (hγ e).le)
    have hp (i : Fin (k+1)) := tri_pos (hγ i)
    have hcoeff : ∑ i, trigamma S / trigamma (γ i) < 1 := by
      calc
        _ < ∑ i, γ i / S := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (by
          intro i _
          apply (div_lt_div_iff₀ (hp i) hS).mpr
          linarith only [scaled_lt (hγ i) (hi i)])
        _ = 1 := by rw [← Finset.sum_div]; exact div_self hS.ne'
    have each (i : Fin (k+1)) : R i = trigamma S / trigamma (γ i) * ∑ j, R j := by
      field_simp [(hp i).ne']
      linarith only [stat i]
    have summed := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => each i)
    rw [← Finset.sum_mul] at summed
    have hz : ∑ i, R i = 0 := by
      have h := mul_eq_zero.mp (show (1 - ∑ i, trigamma S / trigamma (γ i)) * (∑ i, R i) = 0 by
        linarith only [summed])
      exact h.resolve_left (sub_pos.mpr hcoeff).ne'
    refine ⟨hz, fun i => ?_⟩
    have h := each i
    rw [hz, mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  · rintro (rfl | ⟨hz, he⟩) i
    · fin_cases i
      simp [S, Fin.sum_univ_one]
    · have h : R i = 0 := sub_eq_zero.mpr (he i).symm
      change trigamma (γ i) * R i - trigamma S * ∑ j, R j = 0
      rw [h, show (∑ j, R j) = 0 from hz]
      ring
