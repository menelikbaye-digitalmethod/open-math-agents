import OMAStatements.S_oeis_a343913

-- Credit: @CubeJerry (Pell family). With x = d + y, the map (d,y) to (17d+12y, 7d+5y) preserves
-- 7d^2+17 = 12y(d+y) and 12m = 17d^2+19 (checked over Q by linarith); nlinarith then gives 2m^2-1 = x^4+y^4.
theorem OMA.solution : type_of% @OMA.S_oeis_a343913.main :=
  have (B : ℕ) : ∃ d y m : ℕ, B < m ∧ 1 < d ∧ 7*(d:ℚ)^2+17 = 12*y*(d+y) ∧ 12*(m:ℚ) = 17*d^2+19 :=
    B.rec ⟨7, 3, 71, by norm_num⟩ fun B ⟨d, y, m, _⟩ => ⟨17*d+12*y, 7*d+5*y, m+34*(12*d^2+17*d*y+6*y^2),
      by nlinarith, by omega, by simp; linarith, by simp; linarith⟩
  Set.infinite_of_forall_exists_gt fun B => let ⟨d, y, m, hB, hd, _⟩ := this B
    ⟨m, ⟨by omega, d+y, y, by qify; nlinarith, by simpa⟩, hB⟩
