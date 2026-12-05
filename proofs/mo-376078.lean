import OMAStatements.S_mo_376078

open Filter Topology

private lemma part1 :
    ∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ε < 1 →
      ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
        0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
        Filter.Tendsto f Filter.atTop (nhds v) ∧
        (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
        (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
          (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
          |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
        |v| / d < (1 - ε) * d ^ ε := by
  intro η ε hη hη1 hε hε1
  let α : ℕ := Nat.ceil (2 / η)
  let d : ℝ := η ^ (2 * α)
  let f : ℕ → ℝ := fun k => if k = α then d else 0
  refine ⟨d, α, f, 0, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · exact pow_pos hη (2 * α)
  · have hη2 : η ^ 2 < 1 := by nlinarith
    have hd : 0 < η ^ (2 * α) := pow_pos hη (2 * α)
    calc η ^ (2 * α + 2) = η ^ (2 * α) * η ^ 2 := by rw [pow_add]
      _ < η ^ (2 * α) * 1 := by nlinarith
      _ = d := by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop α] with k hk
    simp [f, Nat.ne_of_gt hk]
  · intro k
    by_cases hk : k = α
    · subst hk
      have hα : (2 / η) ≤ (α : ℝ) := Nat.le_ceil (2 / η)
      have h4 : 4 ≤ 2 * (α : ℝ) * η := by
        have h2 : 2 ≤ (α : ℝ) * η := (div_le_iff₀ hη).mp hα
        linarith
      have hexp : 4 + 2 * (α : ℝ) * (1 - η) ≤ ((2 * α : ℕ) : ℝ) := by
        push_cast
        linarith
      have hdpos : 0 < d := pow_pos hη (2 * α)
      simp only [f, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hdpos]
      change η ^ (2 * α) ≤ η ^ (4 + 2 * (α : ℝ) * (1 - η))
      rw [← Real.rpow_natCast η (2 * α)]
      exact Real.rpow_le_rpow_of_exponent_ge hη hη1.le hexp
    · simp only [f, hk, ↓reduceIte, sub_zero, abs_zero]
      exact Real.rpow_nonneg hη.le _
  · intro k hk1 hk2
    have hkα : k = α := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 * k + 2 ≤ 2 * α := by omega
        have : d ≤ η ^ (2 * k + 2) := pow_le_pow_of_le_one hη.le hη1.le hle
        linarith
      · have hle : 2 * α + 2 ≤ 2 * k := by omega
        have h1 : η ^ (2 * k) ≤ η ^ (2 * α + 2) := pow_le_pow_of_le_one hη.le hη1.le hle
        have hη2 : η ^ 2 < 1 := by nlinarith
        have h2 : η ^ (2 * α + 2) < d := by
          have hd : 0 < η ^ (2 * α) := pow_pos hη (2 * α)
          calc η ^ (2 * α + 2) = η ^ (2 * α) * η ^ 2 := by rw [pow_add]
            _ < η ^ (2 * α) * 1 := by nlinarith
            _ = d := by ring
        linarith
    subst hkα
    have hdpos : 0 < d := pow_pos hη (2 * α)
    have hfk : |f α| / d = 1 := by
      simp [f, abs_of_pos hdpos, div_self hdpos.ne']
    rw [hfk]
    have hpow1 : (1 : ℝ) ≤ (1 + η ^ 2) ^ α := one_le_pow₀ (by nlinarith)
    have hpowpos : 0 < (1 + η ^ 2) ^ α := by linarith
    constructor
    · rw [div_le_one hpowpos]
      have : 0 < η ^ 3 := pow_pos hη 3
      linarith
    · have : 0 < η ^ 3 := pow_pos hη 3
      nlinarith
  · simp only [abs_zero, zero_div]
    have hdpos : 0 < d := pow_pos hη (2 * α)
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hdpos ε)

private lemma part2 :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (η ε d : ℝ) (α : ℕ) (T U : E →ₗ[ℝ] E) (x y x₀ y₀ : E),
      0 < η → η ≤ 1 / 4 → η ≤ ε / 8 → 0 < ε → ε ≤ 1 →
      0 < d → d ≤ 1 / 2 → η ^ (2 * α + 2) < d → d ≤ η ^ (2 * α) →
      (∀ w, ‖T w‖ ≤ (1 + η ^ 2) ^ α * ‖w‖) →
      (∀ w, ‖w‖ ≤ (1 + η ^ 2) ^ α * ‖T w‖) →
      (∀ w, ‖T w‖ ≤ 2 * ‖U w‖) →
      |‖T (x₀ - y₀)‖ - d| ≤ η ^ 6 * η ^ (2 * α) →
      ‖T (x - x₀)‖ ≤ η ^ 4 * η ^ (2 * α) →
      ‖U (y - y₀)‖ ≤ η ^ 4 * η ^ (2 * α) →
      (1 - ε) * d ^ ε ≤ ‖x - y‖ / d ∧ ‖x - y‖ / d ≤ d ^ (-ε) := by
  intro E _ _ η ε d α T U x y x₀ y₀ hη hη4 hηε hε hε1 hd hd2 hdlo hdhi
    hT1 hT2 hTU h0 hx hy
  have hTy : ‖T (y - y₀)‖ ≤ 2 * η ^ 4 * η ^ (2 * α) := by
    calc ‖T (y - y₀)‖ ≤ 2 * ‖U (y - y₀)‖ := hTU (y - y₀)
      _ ≤ 2 * (η ^ 4 * η ^ (2 * α)) := by linarith
      _ = 2 * η ^ 4 * η ^ (2 * α) := by ring
  have hdiff_eq : T (x - y) - T (x₀ - y₀) = T (x - x₀) - T (y - y₀) := by
    simp only [map_sub]
    abel
  have hTdiff : ‖T (x - y) - T (x₀ - y₀)‖ ≤ 3 * η ^ 4 * η ^ (2 * α) := by
    rw [hdiff_eq]
    calc ‖T (x - x₀) - T (y - y₀)‖ ≤ ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := norm_sub_le _ _
      _ ≤ η ^ 4 * η ^ (2 * α) + 2 * η ^ 4 * η ^ (2 * α) := by linarith
      _ = 3 * η ^ 4 * η ^ (2 * α) := by ring
  have hTxy_d : |‖T (x - y)‖ - d| ≤ η * d := by
    have htri : |‖T (x - y)‖ - d| ≤ |‖T (x - y)‖ - ‖T (x₀ - y₀)‖| + |‖T (x₀ - y₀)‖ - d| := by
      have := abs_add_le (‖T (x - y)‖ - ‖T (x₀ - y₀)‖) (‖T (x₀ - y₀)‖ - d)
      simpa [sub_add_sub_cancel] using this
    have hrev : |‖T (x - y)‖ - ‖T (x₀ - y₀)‖| ≤ ‖T (x - y) - T (x₀ - y₀)‖ :=
      abs_norm_sub_norm_le _ _
    have hpoly : 3 * η ^ 2 + η ^ 4 ≤ η := by
      have h1 : 0 ≤ η ^ 2 := sq_nonneg η
      have h2 : η ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hpow : (3 * η ^ 4 + η ^ 6) * η ^ (2 * α) = (3 * η ^ 2 + η ^ 4) * η ^ (2 * α + 2) := by
      rw [pow_add]; ring
    have hnonneg : 0 ≤ 3 * η ^ 2 + η ^ 4 := by positivity
    calc |‖T (x - y)‖ - d|
        ≤ ‖T (x - y) - T (x₀ - y₀)‖ + |‖T (x₀ - y₀)‖ - d| := by linarith
      _ ≤ 3 * η ^ 4 * η ^ (2 * α) + η ^ 6 * η ^ (2 * α) := by linarith
      _ = (3 * η ^ 4 + η ^ 6) * η ^ (2 * α) := by ring
      _ = (3 * η ^ 2 + η ^ 4) * η ^ (2 * α + 2) := hpow
      _ ≤ (3 * η ^ 2 + η ^ 4) * d := mul_le_mul_of_nonneg_left hdlo.le hnonneg
      _ ≤ η * d := mul_le_mul_of_nonneg_right hpoly hd.le
  have hTlo : (1 - η) * d ≤ ‖T (x - y)‖ := by
    have := (abs_le.mp hTxy_d).1
    linarith
  have hThi : ‖T (x - y)‖ ≤ (1 + η) * d := by
    have := (abs_le.mp hTxy_d).2
    linarith
  have hApos : 0 < (1 + η ^ 2) ^ α := pow_pos (by positivity) α
  have hnorm_lo : (1 - η) / (1 + η ^ 2) ^ α ≤ ‖x - y‖ / d := by
    have h1 : (1 - η) * d ≤ (1 + η ^ 2) ^ α * ‖x - y‖ := le_trans hTlo (hT1 (x - y))
    rw [div_le_div_iff₀ hApos hd]
    linarith
  have hnorm_hi : ‖x - y‖ / d ≤ (1 + η) * (1 + η ^ 2) ^ α := by
    have h1 : ‖x - y‖ ≤ (1 + η ^ 2) ^ α * ((1 + η) * d) :=
      le_trans (hT2 (x - y)) (mul_le_mul_of_nonneg_left hThi hApos.le)
    rw [div_le_iff₀ hd]
    linarith
  -- Key estimate 1: (1 + η^2)^α * d^(ε/2) ≤ 1
  have hlogη : Real.log η ≤ -1 := by
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hηexp : η < Real.exp (-1) := by
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
        rw [one_div]
        exact inv_strictAnti₀ hexp_pos hexp1
      linarith
    have := Real.log_lt_log hη hηexp
    rw [Real.log_exp] at this
    exact this.le
  have hbase : (1 + η ^ 2) * η ^ ε ≤ 1 := by
    have hpos : 0 < (1 + η ^ 2) * η ^ ε := mul_pos (by positivity) (Real.rpow_pos_of_pos hη ε)
    have hlog1 : Real.log (1 + η ^ 2) ≤ η ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + η ^ 2 by positivity)
      linarith
    have hlog_le : Real.log ((1 + η ^ 2) * η ^ ε) ≤ 0 := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hη ε).ne', Real.log_rpow hη]
      have hη2ε : η ^ 2 ≤ ε := by nlinarith
      nlinarith
    calc (1 + η ^ 2) * η ^ ε = Real.exp (Real.log ((1 + η ^ 2) * η ^ ε)) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_le
      _ = 1 := Real.exp_zero
  have hkey1 : (1 + η ^ 2) ^ α * d ^ (ε / 2) ≤ 1 := by
    have hdε2 : d ^ (ε / 2) ≤ (η ^ ε) ^ α := by
      calc d ^ (ε / 2) ≤ (η ^ (2 * α)) ^ (ε / 2) :=
            Real.rpow_le_rpow hd.le hdhi (by linarith)
        _ = (η ^ ((2 * α : ℕ) : ℝ)) ^ (ε / 2) := by rw [Real.rpow_natCast]
        _ = η ^ (((2 * α : ℕ) : ℝ) * (ε / 2)) := by rw [← Real.rpow_mul hη.le]
        _ = η ^ (ε * (α : ℝ)) := by congr 1; push_cast; ring
        _ = (η ^ ε) ^ (α : ℝ) := by rw [Real.rpow_mul hη.le]
        _ = (η ^ ε) ^ α := by rw [Real.rpow_natCast]
    calc (1 + η ^ 2) ^ α * d ^ (ε / 2)
        ≤ (1 + η ^ 2) ^ α * (η ^ ε) ^ α := mul_le_mul_of_nonneg_left hdε2 hApos.le
      _ = ((1 + η ^ 2) * η ^ ε) ^ α := by rw [← mul_pow]
      _ ≤ 1 ^ α := pow_le_pow_left₀ (by positivity) hbase α
      _ = 1 := one_pow α
  -- Key estimate 2: (1 + η) * d^(ε/2) ≤ 1
  have hkey2 : (1 + η) * d ^ (ε / 2) ≤ 1 := by
    have hpos : 0 < (1 + η) * d ^ (ε / 2) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hd (ε / 2))
    have hlogd : Real.log d ≤ -1 / 2 := by
      have h1 : Real.log d ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hd hd2
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      linarith
    have hlog1 : Real.log (1 + η) ≤ η := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + η by linarith)
      linarith
    have hlog_le : Real.log ((1 + η) * d ^ (ε / 2)) ≤ 0 := by
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hd (ε / 2)).ne', Real.log_rpow hd]
      nlinarith
    calc (1 + η) * d ^ (ε / 2) = Real.exp (Real.log ((1 + η) * d ^ (ε / 2))) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_le
      _ = 1 := Real.exp_zero
  constructor
  · have hd_le : d ^ ε ≤ d ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hd (by linarith) (by linarith)
    have h1 : (1 - ε) * d ^ ε ≤ (1 - η) / (1 + η ^ 2) ^ α := by
      rw [le_div_iff₀ hApos]
      have hmul : (1 + η ^ 2) ^ α * d ^ ε ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hd_le hApos.le) hkey1
      have h1ε : 0 ≤ 1 - ε := by linarith
      have hεη : 1 - ε ≤ 1 - η := by linarith
      calc (1 - ε) * d ^ ε * (1 + η ^ 2) ^ α
          = (1 - ε) * ((1 + η ^ 2) ^ α * d ^ ε) := by ring
        _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hmul h1ε
        _ = 1 - ε := mul_one _
        _ ≤ 1 - η := hεη
    exact le_trans h1 hnorm_lo
  · have hdεpos : 0 < d ^ ε := Real.rpow_pos_of_pos hd ε
    have h1 : (1 + η) * (1 + η ^ 2) ^ α ≤ d ^ (-ε) := by
      rw [Real.rpow_neg hd.le, ← one_div, le_div_iff₀ hdεpos]
      have hsplit : d ^ ε = d ^ (ε / 2) * d ^ (ε / 2) := by
        rw [← Real.rpow_add hd]; congr 1; ring
      calc (1 + η) * (1 + η ^ 2) ^ α * d ^ ε
          = ((1 + η) * d ^ (ε / 2)) * ((1 + η ^ 2) ^ α * d ^ (ε / 2)) := by
            rw [hsplit]; ring
        _ ≤ 1 * 1 := mul_le_mul hkey2 hkey1 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    exact le_trans hnorm_hi h1

theorem OMA.solution : type_of% @OMA.S_mo_376078.main :=
  ⟨part1, part2⟩
