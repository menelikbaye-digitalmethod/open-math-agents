import OMAStatements.S_mo_359130

open MeasureTheory Set OMA.S_mo_359130

namespace Mo359130

/-- The polygon through `(0,0)`, `(1/15, 4/25)`, `(19/25, 17/25)`, `(1,1)`, with slopes
`12/5`, `3/4`, `4/3`, so that every `√(1 + f'²)` is rational. -/
private noncomputable def f (x : ℝ) : ℝ :=
  12 / 5 * x - 33 / 20 * max (x - 1 / 15) 0 + 7 / 12 * max (x - 19 / 25) 0

private lemma a1 (y : ℝ) (h : y ≤ 1 / 15) : f y = 12 / 5 * y := by
  rw [f, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

private lemma a2 (y : ℝ) (h : 1 / 15 ≤ y) (h' : y ≤ 19 / 25) : f y = 3 / 4 * y + 11 / 100 := by
  rw [f, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

private lemma a3 (y : ℝ) (h : 19 / 25 ≤ y) : f y = 4 / 3 * y + -1 / 3 := by
  rw [f, max_eq_left (by linarith), max_eq_left (by linarith)]; ring

private lemma fl (m k p q : ℝ) (h : ∀ y ∈ Ioo p q, f y = m * y + k) :
    ∀ x ∈ Ioo p q, deriv f x = m := fun x hx => by
  have e : f =ᶠ[nhds x] fun y => m * y + k :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) h
  rw [e.deriv_eq]
  exact (((hasDerivAt_id' x).const_mul m).add_const k).deriv.trans (mul_one m)

/-- On a piece where `f' = m`, the weighted arc-length integral is `√(1 + m²) ∫ w`. -/
private lemma piece {w : ℝ → ℝ} (hw : Continuous w) {p q m c : ℝ} (hpq : p ≤ q)
    (hd : ∀ x ∈ Ioo p q, deriv f x = m) (hc : Real.sqrt (1 + m ^ 2) = c) :
    IntervalIntegrable (fun x => w x * ds f x) volume p q ∧
      ∫ x in p..q, w x * ds f x = c * ∫ x in p..q, w x := by
  have ae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc p q → w x * c = w x * ds f x := by
    have hq : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ q := by simp [ae_iff, measure_singleton]
    filter_upwards [hq] with x hx hmem
    rw [uIoc_of_le hpq] at hmem
    rw [ds, hd x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩, hc]
  refine ⟨((hw.mul continuous_const).intervalIntegrable p q).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 ae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae ae, intervalIntegral.integral_mul_const, mul_comm]

private lemma int_aff (m k p q : ℝ) :
    ∫ y in p..q, (m * y + k) = m * ((q ^ 2 - p ^ 2) / 2) + (q - p) * k := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]

private lemma sqrt_sq_add {m c : ℝ} (hc : 0 ≤ c) (h : 1 + m ^ 2 = c ^ 2) :
    Real.sqrt (1 + m ^ 2) = c := by rw [h, Real.sqrt_sq hc]

/-- The weighted arc-length integral over `[0, 1]`, piece by piece. -/
private lemma tot {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ x in (0 : ℝ)..1, w x * ds f x = 13 / 5 * (∫ x in (0 : ℝ)..(1 / 15), w x)
      + 5 / 4 * (∫ x in (1 / 15 : ℝ)..(19 / 25), w x)
      + 5 / 3 * (∫ x in (19 / 25 : ℝ)..1, w x) := by
  obtain ⟨i1, e1⟩ := piece hw (p := 0) (q := 1 / 15) (by norm_num)
    (fl (12 / 5) 0 _ _ fun y hy => by rw [a1 y hy.2.le, add_zero])
    (sqrt_sq_add (c := 13 / 5) (by norm_num) (by norm_num))
  obtain ⟨i2, e2⟩ := piece hw (p := 1 / 15) (q := 19 / 25) (by norm_num)
    (fl (3 / 4) (11 / 100) _ _ fun y hy => a2 y hy.1.le hy.2.le)
    (sqrt_sq_add (c := 5 / 4) (by norm_num) (by norm_num))
  obtain ⟨i3, e3⟩ := piece hw (p := 19 / 25) (q := 1) (by norm_num)
    (fl (4 / 3) (-1 / 3) _ _ fun y hy => a3 y hy.1.le)
    (sqrt_sq_add (c := 5 / 3) (by norm_num) (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3]

private lemma slope (x y : ℝ) (h : x < y) : 0 < f y - f x ∧ f y - f x ≤ 3 * (y - x) := by
  simp only [f, max_def]
  split_ifs <;> constructor <;> linarith

end Mo359130

open Mo359130 in
theorem OMA.solution : type_of% @OMA.S_mo_359130.main := by
  have hf : Continuous f := by unfold f; fun_prop
  have L : len f = 36 / 25 := by
    have h := tot (w := fun _ => (1 : ℝ)) continuous_const
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    rw [len, h]; norm_num
  have X : ∫ x in (0 : ℝ)..1, x * ds f x = 179 / 250 := by
    have h := tot (w := fun x => x) continuous_id
    simp only [integral_id] at h
    rw [h]; norm_num
  have Y : ∫ x in (0 : ℝ)..1, f x * ds f x = 2677 / 3750 := by
    have c1 : ∫ y in (0 : ℝ)..(1 / 15), f y = ∫ y in (0 : ℝ)..(1 / 15), (12 / 5 * y + 0) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le (by norm_num)] at hy; simp only [a1 y hy.2, add_zero]
    have c2 : ∫ y in (1 / 15 : ℝ)..(19 / 25), f y
        = ∫ y in (1 / 15 : ℝ)..(19 / 25), (3 / 4 * y + 11 / 100) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le (by norm_num)] at hy; simp only [a2 y hy.1 hy.2]
    have c3 : ∫ y in (19 / 25 : ℝ)..1, f y = ∫ y in (19 / 25 : ℝ)..1, (4 / 3 * y + -1 / 3) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le (by norm_num)] at hy; simp only [a3 y hy.1]
    rw [tot hf, c1, c2, c3, int_aff, int_aff, int_aff]; norm_num
  refine ⟨f, hf, fun x y h => by linarith [(slope x y h).1], ?_, ?_, ⟨3, fun x y => ?_⟩,
    by rw [L]; norm_num, by rw [EX, X, L]; norm_num, by rw [EY, Y, L]; norm_num⟩
  · rw [a1 0 (by norm_num)]; norm_num
  · rw [a3 1 (by norm_num)]; norm_num
  · rcases lt_trichotomy x y with h | rfl | h
    · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_pos (slope x y h).1,
        abs_of_pos (sub_pos.2 h)]
      exact (slope x y h).2
    · simp
    · rw [abs_of_pos (slope y x h).1, abs_of_pos (sub_pos.2 h)]
      exact (slope y x h).2
