import OMAStatements.S_oeis_a147306

-- Proof. The admissible triple 1 + 2303 = 2304 has radical 1974 < 2304 (kernel computation), so
-- merit m > 1. Take eps = (m - 1)/2. Every record C > 2304 has merit above m > 1 + eps, which
-- forces log rad > 0 and rad^(1+eps) < C; such triples are finitely many by the ABC conjecture.

open OMA.S_oeis_a147306 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147306.main := by
  intro habc
  have hm : 1 < merit 1 2303 2304 := by
    rw [merit, show radical (1 * 2303 * 2304) = 1974 by decide +kernel,
      lt_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ((Set.finite_Iic 2304).union ((habc _ (by linarith : 0 < (merit 1 2303 2304 - 1) / 2)).image
    fun t => t.2.2)).subset ?_
  rintro c ⟨a, b, ⟨h, -⟩, hrec⟩
  obtain ⟨ha, hb, rfl, -⟩ := id h
  by_cases hs : a + b ≤ 2304
  · exact .inl hs
  have hw : merit 1 2303 2304 < Real.log (a + b : ℕ) / Real.log (radical (a * b * (a + b))) :=
    hrec 1 2303 2304 (by omega) ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, 8, 2, by decide⟩
  refine .inr ⟨(a, b, a + b), ⟨h, ?_⟩, rfl⟩
  have hc : 0 < Real.log (a + b : ℕ) := Real.log_pos (by norm_cast; omega)
  have hr := (div_pos_iff_of_pos_left hc).mp (one_pos.trans (hm.trans hw))
  have := (Real.log_pos_iff (by positivity)).mp hr
  dsimp only
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity)]
  nlinarith [(lt_div_iff₀ hr).mp hw]
