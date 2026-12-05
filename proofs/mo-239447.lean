import OMAStatements.S_mo_239447

open OMA.S_mo_239447

theorem OMA.solution : type_of% @OMA.S_mo_239447.main := by
  intro H
  let b (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 2)
  let c (t : ℝ) : ℝ := Real.smoothTransition (1 - 3 * t)
  let r (t : ℝ) : Quaternion ℝ := ⟨0, 0, b t, c t⟩
  let h (w : ℝ) : Quaternion ℝ := ⟨1, w, 0, 0⟩
  have hb : ∀ n : ℕ, ContDiff ℝ n b := fun _ => Real.smoothTransition.contDiff.comp (by fun_prop)
  have hc : ∀ n : ℕ, ContDiff ℝ n c := fun _ => Real.smoothTransition.contDiff.comp (by fun_prop)
  have hbd (t : ℝ) : DifferentiableAt ℝ b t := ((hb 1).differentiable (by norm_num)).differentiableAt
  have hcd (t : ℝ) : DifferentiableAt ℝ c t := ((hc 1).differentiable (by norm_num)).differentiableAt
  have hr : ∀ (i : Fin 4) (n : ℕ), ContDiff ℝ n (fun t => coords (r t) i) := fun i n => by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact hb n
    · exact hc n
  have hh : ∀ (i : Fin 4) (n : ℕ), ContDiff ℝ n (fun w => coords (h w) i) := fun i n => by
    fin_cases i <;> first | exact contDiff_const | exact contDiff_id
  have hS (t w : ℝ) : coords (r t * h w) = WithLp.toLp 2 ![0, 0, b t + c t * w, c t - b t * w] := by
    unfold coords
    rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ext i; fin_cases i <;> simp [r, h] <;> ring
  have hT (t w : ℝ) : coords (h w * r t) = WithLp.toLp 2 ![0, 0, b t - w * c t, c t + w * b t] := by
    unfold coords
    rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ext i; fin_cases i <;> simp [r, h] <;> ring
  have hF : ∀ t w : ℝ, mixed (fun x y => r x * h y) t w = mixed (fun x y => h y * r x) t w := by
    intro t w
    have hwron : c t * deriv b t = b t * deriv c t := by
      rcases lt_or_ge t (1 / 2) with ht | ht
      · have hev : b =ᶠ[nhds t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds ht] with x hx
          exact Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hx])
        rw [hev.deriv_eq, hev.eq_of_nhds]; simp
      · have hev : c =ᶠ[nhds t] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds (by linarith : (1 / 3 : ℝ) < t)] with x hx
          exact Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Ioi.mp hx])
        rw [hev.deriv_eq, hev.eq_of_nhds]; simp
    have d1 : deriv (fun x => b x + c x * w) t = deriv b t + deriv c t * w :=
      ((hbd t).hasDerivAt.add ((hcd t).hasDerivAt.mul_const w)).deriv
    have d2 : deriv (fun x => c x - b x * w) t = deriv c t - deriv b t * w :=
      ((hcd t).hasDerivAt.sub ((hbd t).hasDerivAt.mul_const w)).deriv
    have d3 : deriv (fun x => b x - w * c x) t = deriv b t - w * deriv c t :=
      ((hbd t).hasDerivAt.sub ((hcd t).hasDerivAt.const_mul w)).deriv
    have d4 : deriv (fun x => c x + w * b x) t = deriv c t + w * deriv b t :=
      ((hcd t).hasDerivAt.add ((hbd t).hasDerivAt.const_mul w)).deriv
    have e1 : deriv (fun y => b t + c t * y) w = c t := by
      simpa using (((hasDerivAt_id w).const_mul (c t)).const_add (b t)).deriv
    have e2 : deriv (fun y => c t - b t * y) w = -b t := by
      simpa using (((hasDerivAt_id w).const_mul (b t)).const_sub (c t)).deriv
    have e3 : deriv (fun y => b t - y * c t) w = -c t := by
      simpa using (((hasDerivAt_id w).mul_const (c t)).const_sub (b t)).deriv
    have e4 : deriv (fun y => c t + y * b t) w = b t := by
      simpa using (((hasDerivAt_id w).mul_const (b t)).const_add (c t)).deriv
    simp only [mixed, hS, hT, Fin.sum_univ_four, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, deriv_const, zero_mul, zero_add,
      d1, d2, d3, d4, e1, e2, e3, e4]
    linarith
  obtain ⟨L, hL⟩ := (H r h hr hh).mpr hF
  have hb0 : b 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hc0 : c 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hb1 : b 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hc1 : c 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hdist := L.dist_eq (coords (r 0 * h 0)) (coords (r 1 * h 1))
  rw [hL 0 0, hL 1 1, hS, hS, hT, hT, hb0, hc0, hb1, hc1,
    EuclideanSpace.dist_eq, EuclideanSpace.dist_eq] at hdist
  have hsq := congrArg (· ^ 2) hdist
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  simp [Fin.sum_univ_four, Real.dist_eq] at hsq
