import OMAStatements.S_mo_344987

theorem OMA.solution : type_of% @OMA.S_mo_344987.main := by
  refine ⟨fun ε δ M x hε hδ hx h => ?_, fun ε δ hε hδ => ?_⟩
  · have hM : x ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    have hs : 0 < ε + δ := add_pos hε hδ
    have hεδ : 0 < ε * δ := mul_pos hε hδ
    -- `x₀` is the leading term and `η ≤ ε` the effective small parameter.
    set x₀ := δ / (ε + δ) with hx₀
    set η := ε * δ / (ε + δ) with hη
    have h0 : 0 < x₀ := div_pos hδ hs
    have h1 : x₀ ≤ 1 := (div_le_one hs).2 (by linarith)
    have hη0 : 0 < η := div_pos hεδ hs
    have hηε : η ≤ ε := (div_le_iff₀ hs).2 (by nlinarith)
    -- The equation in fixed-point form: `x = x₀ - η x²`.
    have hq : x - x₀ = -(η * x ^ 2) := by
      have e1 : x₀ * (ε + δ) = δ := div_mul_cancel₀ δ hs.ne'
      have e2 : η * (ε + δ) = ε * δ := div_mul_cancel₀ _ hs.ne'
      have e : (x - x₀ + η * x ^ 2) * (ε + δ) = 0 := by
        linear_combination h - e1 + x ^ 2 * e2
      linarith [(mul_eq_zero.1 e).resolve_right hs.ne']
    have b2 : |x - x₀| ≤ M ^ 2 * ε := by
      rw [hq, abs_neg, abs_of_nonneg (mul_nonneg hη0.le (sq_nonneg x)), mul_comm (M ^ 2)]
      exact mul_le_mul hηε hM (sq_nonneg x) hε.le
    refine ⟨?_, b2, ?_⟩
    · have e : ε * x + δ * (x - 1) = -(ε * δ * x ^ 2) := by linarith
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg hεδ.le (sq_nonneg x)), mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left hM hεδ.le
    · have e3 : ε * δ ^ 3 / (ε + δ) ^ 3 = η * x₀ ^ 2 := by
        rw [hη, hx₀, div_pow, div_mul_div_comm]; congr 1 <;> ring
      have e4 : x - (x₀ - ε * δ ^ 3 / (ε + δ) ^ 3) = -(η * (x - x₀) * (x + x₀)) := by
        rw [e3]; linear_combination hq
      have b3 : |x + x₀| ≤ M + 1 :=
        (abs_add_le x x₀).trans (add_le_add hx (by rw [abs_of_pos h0]; exact h1))
      rw [e4, abs_neg, abs_mul, abs_mul, abs_of_pos hη0]
      calc η * |x - x₀| * |x + x₀| ≤ ε * (M ^ 2 * ε) * (M + 1) :=
            mul_le_mul (mul_le_mul hηε b2 (abs_nonneg _) hε.le) b3 (abs_nonneg _)
              (mul_nonneg hε.le (mul_nonneg (sq_nonneg M) hε.le))
        _ = M ^ 2 * (M + 1) * ε ^ 2 := by ring
  · -- Existence by the intermediate value theorem on `[0, 1]`.
    have hc : ContinuousOn (fun x : ℝ => ε * δ * x ^ 2 + ε * x + δ * (x - 1)) (Set.Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := intermediate_value_Ioo zero_le_one hc
      (show (0 : ℝ) ∈ Set.Ioo (ε * δ * (0 : ℝ) ^ 2 + ε * 0 + δ * (0 - 1))
        (ε * δ * (1 : ℝ) ^ 2 + ε * 1 + δ * (1 - 1)) from
        ⟨by nlinarith, by nlinarith [mul_pos hε hδ]⟩)
    have hx' : ε * δ * x ^ 2 + ε * x + δ * (x - 1) = 0 := hx
    refine ⟨x, hx0, hx1, hx', fun y hy => ?_⟩
    -- The two roots sum to `-(ε + δ) / (ε δ)`.
    have e : (y - x) * (ε * δ * (y + x) + (ε + δ)) = 0 := by linear_combination hy - hx'
    rcases mul_eq_zero.1 e with h | h
    · exact Or.inl (by linarith)
    · refine Or.inr ?_
      have e' : 1 / ε + 1 / δ = (ε + δ) / (ε * δ) := by
        rw [div_add_div _ _ hε.ne' hδ.ne']; ring
      rw [e', lt_neg, div_lt_iff₀ (mul_pos hε hδ)]
      nlinarith [mul_pos (mul_pos hε hδ) hx0]
