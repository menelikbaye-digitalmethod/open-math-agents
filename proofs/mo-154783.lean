import OMAStatements.S_mo_154783

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154783.main) := by
  intro h
  let g (x : ℝ) := x ^ 2 + 1
  have hg (x : ℝ) : 1 ≤ g x := by dsimp [g]; linarith [sq_nonneg x]
  have hdiff : deriv g = fun x => 2 * x := by
    funext x
    have hd := (hasDerivAt_pow 2 x).add_const (1 : ℝ)
    simpa [g] using hd.deriv
  have hdiff₂ : iteratedDeriv 2 g = fun _ => 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdiff]
    funext x
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv
  have hzero : {x : ℝ | g x = 0} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (ne_of_gt (zero_lt_one.trans_le (hg x))) hx
  obtain ⟨L, C, hC, hL, hbound⟩ := h 2 g (1 / 4)
    (by norm_num) (by norm_num) (by dsimp [g]; fun_prop)
    (by intro x; rw [hdiff₂]; norm_num) (by rw [hzero]; simp)
  have hz (z : ℝ) (hzL : z ∈ L) : z = 0 := by
    obtain ⟨j, hj, hj'⟩ := hL z hzL
    interval_cases j
    · rw [iteratedDeriv_zero] at hj'
      linarith [hg z]
    · rw [iteratedDeriv_one, hdiff] at hj'
      linarith
  cases L with
  | nil =>
    let x := C⁻¹ + 1
    have hb := (hbound x (by simp)).2
    simp only [List.map_nil, List.prod_nil, mul_one, abs_of_nonneg (zero_le_one.trans (hg x))] at hb
    have hpos : 0 < C⁻¹ := inv_pos.mpr hC
    dsimp [g, x] at hb
    nlinarith [sq_nonneg C⁻¹]
  | cons z L =>
    let x := min 1 (C / 2)
    have hx : 0 < x := lt_min (by norm_num) (by positivity)
    have hx₁ : x ≤ 1 := min_le_left _ _
    have hx₂ : x ≤ C / 2 := min_le_right _ _
    have hxL : x ∉ z :: L := fun hm => hx.ne' (hz x hm)
    have hz₀ := hz z (by simp)
    have hp (K : List ℝ) (hK : ∀ z' ∈ K, z' = 0) :
        (K.map (fun z' => |x - z'|)).prod ≤ 1 := by
      induction K with
      | nil => simp
      | cons z' K ih =>
        rw [List.map_cons, List.prod_cons, hK z' (by simp), sub_zero, abs_of_pos hx]
        have hK' (w : ℝ) (hw : w ∈ K) : w = 0 := hK w (by simp [hw])
        exact (mul_le_mul_of_nonneg_left (ih hK') hx.le).trans (by simpa using hx₁)
    have hs := hp L (fun w hw => hz w (by simp [hw]))
    have hb := (hbound x hxL).2
    rw [List.map_cons, List.prod_cons, hz₀, sub_zero, abs_of_pos hx,
      abs_of_nonneg (zero_le_one.trans (hg x))] at hb
    have hlast : C⁻¹ * x ≤ 1 / 2 := by
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hC).2 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ C⁻¹ * x by positivity)
    rw [mul_assoc, mul_one] at hmul
    linarith [hg x]
