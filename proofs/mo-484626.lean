import OMAStatements.S_mo_484626

/-!
Proof. If `x` and `q` lie in the same open gap of the level-`n` Farey fractions, then `n < den q`:
otherwise `q` itself is a level-`n` fraction inside the gap. So the supremum in `fareyDist x q` is at
most `den q - 1` and `fareyDist x q ≥ 1 / den q`. A rational `q` with
`fareyDist x q ≤ C / (den q)^α` then has `1 / den q ≤ C / (den q)^2`, i.e. `den q ≤ C`, and only
finitely many rationals in `(0, 1)` have bounded denominator. No property of `x` is used.
-/

open OMA.S_mo_484626

theorem OMA.solution : type_of% @OMA.S_mo_484626.main := by
  intro x _ _ α hα
  rintro ⟨C, hC, hinf⟩
  apply hinf
  -- every q in the set has `den q ≤ C`
  have key : ∀ q : ℚ, q ∈ Set.Ioo 0 1 → (1 : ℝ) / (q.den : ℝ) ≤ fareyDist x q := by
    intro q _
    have hub : ∀ n ∈ {n | common x q n}, n ≤ q.den - 1 := by
      rintro n ⟨_, a, ha, b, hb, hgap, _, hq⟩
      by_contra hn
      have hn' : q.den ≤ n := by omega
      apply hgap q ⟨le_of_lt (lt_of_le_of_lt ha.1 hq.1), le_of_lt (lt_of_lt_of_le hq.2 hb.2.1), hn'⟩
      exact hq
    have hs : sSup {n | common x q n} ≤ q.den - 1 := csSup_le' hub
    have hd : 1 ≤ q.den := q.den_pos
    have hs' : ((sSup {n | common x q n} : ℕ) : ℝ) + 1 ≤ (q.den : ℝ) := by
      have : sSup {n | common x q n} + 1 ≤ q.den := by omega
      exact_mod_cast this
    unfold fareyDist
    apply one_div_le_one_div_of_le _ hs'
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge C
  have hsub : {q : ℚ | q ∈ Set.Ioo 0 1 ∧ fareyDist x q ≤ C / (q.den : ℝ) ^ α} ⊆
      (fun p : ℤ × ℤ => (p.1 : ℚ) / (p.2 : ℚ)) '' (Set.Icc (0 : ℤ) N ×ˢ Set.Icc (0 : ℤ) N) := by
    rintro q ⟨hq, hle⟩
    have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have h1 := le_trans (key q hq) hle
    have hpow : (q.den : ℝ) ^ (2 : ℝ) ≤ (q.den : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hd1 hα.le
    have hpow2 : (q.den : ℝ) ^ (2 : ℝ) = (q.den : ℝ) * q.den := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hpos : (0 : ℝ) < q.den := by linarith
    have hα' : (0 : ℝ) < (q.den : ℝ) ^ α := by positivity
    have h2 : (q.den : ℝ) ^ α ≤ C * q.den := by
      rw [div_le_div_iff₀ hpos hα'] at h1
      linarith
    have hden : (q.den : ℝ) ≤ C := by
      have : (q.den : ℝ) * q.den ≤ C * q.den := by rw [← hpow2]; linarith
      exact le_of_mul_le_mul_right this hpos
    have hdenN : (q.den : ℤ) ≤ N := by
      have : (q.den : ℝ) ≤ N := le_trans hden hN
      exact_mod_cast this
    have hnum : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have hq0 : (0 : ℚ) < q := hq.1
    have hq1 : q < 1 := hq.2
    have hdq : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have hn0 : (0 : ℚ) ≤ q.num := by rw [hnum]; positivity
    have hn1 : (q.num : ℚ) ≤ q.den := by rw [hnum]; nlinarith
    have hn0' : (0 : ℤ) ≤ q.num := by exact_mod_cast hn0
    have hn1' : q.num ≤ (q.den : ℤ) := by exact_mod_cast hn1
    refine ⟨(q.num, (q.den : ℤ)), ⟨⟨hn0', le_trans hn1' hdenN⟩, ⟨by positivity, hdenN⟩⟩, ?_⟩
    simp only [Int.cast_natCast]
    exact Rat.num_div_den q
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _ |>.subset hsub
