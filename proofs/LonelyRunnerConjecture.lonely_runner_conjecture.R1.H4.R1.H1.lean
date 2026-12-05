import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1

-- Credit: @Oceanswave

/-!
Proves `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H1`: lifts the integer modular
witness `(q, a)` to the rational time `t = (a : ℝ) / (q : ℝ)`, writes
`t * w i = (a * w i / q : ℤ) + ((a * w i) % q : ℝ) / q`, and deduces
`dist ((t * w i : ℝ) : UnitAddCircle) 0 ≥ 1 / (k + 1)` via `UnitAddCircle.norm_eq`.
-/

private lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (m : ℤ)
    (h1 : (m : ℝ) + δ ≤ x) (h2 : x ≤ (m : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set z : ℤ := round x
  rcases le_or_gt z m with hzm | hmz
  · have hzm' : (z : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hzm
    exact (show δ ≤ x - (z : ℝ) by linarith).trans (le_abs_self _)
  · have hmz1 : m + 1 ≤ z := Int.add_one_le_iff.mpr hmz
    have hmz' : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hmz1
    exact (show δ ≤ -(x - (z : ℝ)) by linarith).trans (neg_le_abs _)

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1.H1 := by
  intro h2 k hk w hw_pos hw_mono hw_gcd hdvd hlac hbdd
  obtain ⟨q, a, hq1, _, hmod⟩ := h2 k hk w hw_pos hw_mono hw_gcd hdvd hlac hbdd
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => ?_⟩
  set quo : ℕ := (a * w i) / q
  set rem : ℕ := (a * w i) % q
  have hdiv : q * quo + rem = a * w i := Nat.div_add_mod (a * w i) q
  have hcast_div : (q : ℝ) * (quo : ℝ) + (rem : ℝ) = (a : ℝ) * (w i : ℝ) := by
    exact_mod_cast hdiv
  have hmul_eq : (a : ℝ) / (q : ℝ) * (w i : ℝ) = ((quo : ℤ) : ℝ) + (rem : ℝ) / (q : ℝ) := by
    rw [Int.cast_natCast]
    field_simp [hq_pos.ne']
    linarith
  rw [hmul_eq]
  obtain ⟨hlo_nat, hhi_nat⟩ := hmod i
  have hlo_r : (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (rem : ℝ) := by exact_mod_cast hlo_nat
  have hhi_r : ((k + 1 : ℕ) : ℝ) * (rem : ℝ) ≤ (k : ℝ) * (q : ℝ) := by exact_mod_cast hhi_nat
  have hlo : 1 / ((k + 1 : ℕ) : ℝ) ≤ (rem : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hk1_pos hq_pos]
    linarith
  have hhi : (rem : ℝ) / (q : ℝ) ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
    have hsub : 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hk1_ne]
      ring
    rw [hsub, div_le_div_iff₀ hq_pos hk1_pos]
    linarith
  exact unitAddCircle_dist_ge_of_Icc _ (1 / ((k + 1 : ℕ) : ℝ)) (quo : ℤ)
    (by linarith) (by linarith)
