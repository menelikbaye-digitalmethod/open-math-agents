import OMAStatements.S_oeis_a147639

open OMA.S_oeis_a147639 UniqueFactorizationMonoid

private theorem witnessAdmissible : admissible 5 27 32 := by
  exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, 5, by decide⟩

private theorem witnessRadical : radical (5 * 27 * 32 : ℕ) = 30 := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h2 : Nat.Prime 2 := by decide
  rw [Nat.radical_eq_prod_primeFactors,
    show (5 * 27 * 32 : ℕ) = 5 * 3 ^ 3 * 2 ^ 5 by decide,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
    h5.primeFactors, h3.primeFactors, h2.primeFactors]
  decide

private theorem witnessMerit : 1 < merit 5 27 32 := by
  unfold merit
  rw [witnessRadical]
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < (30 : ℕ)))).mpr
  rw [one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private theorem radicalPower_lt_of_merit {a b c : ℕ} {ε : ℝ} (h : abcTriple a b c)
    (hmerit : 1 + ε < merit a b c) :
    ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ) := by
  obtain ⟨ha, hb, hsum, _⟩ := h
  have hc : 1 < c := by omega
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hprod : 1 < a * b * c :=
    lt_of_lt_of_le hc (by simpa only [one_mul] using Nat.mul_le_mul_right c hab)
  have hrad : (1 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_lt_radical_iff.mpr hprod
  have hradPos : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by linarith
  have hcPos : (0 : ℝ) < (c : ℝ) := by
    exact_mod_cast (show 0 < c by omega)
  unfold merit at hmerit
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hradPos _) hcPos).mp
  rw [Real.log_rpow hradPos]
  exact (lt_div_iff₀ (Real.log_pos hrad)).mp hmerit

theorem OMA.solution : type_of% @OMA.S_oeis_a147639.main := by
  intro habc
  let ε : ℝ := (merit 5 27 32 - 1) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith [witnessMerit]
  have hthreshold : 1 + ε < merit 5 27 32 := by
    dsimp [ε]
    linarith [witnessMerit]
  have hfinite := (habc ε hε).image (fun t : ℕ × ℕ × ℕ => t.2.2)
  refine ((Set.finite_Iic (32 : ℕ)).union hfinite).subset ?_
  intro c hc
  by_cases hc32 : c ≤ 32
  · exact Or.inl hc32
  · obtain ⟨a, b, hadm, _, hearlier⟩ := hc
    have hmerit := hthreshold.trans (hearlier 5 27 32 (lt_of_not_ge hc32) witnessAdmissible)
    exact Or.inr ⟨(a, b, c), ⟨hadm.1, radicalPower_lt_of_merit hadm.1 hmerit⟩, rfl⟩
