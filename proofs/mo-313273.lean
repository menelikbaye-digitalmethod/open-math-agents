import OMAStatements.S_mo_313273
import Mathlib

-- Problem: Approximation of an irrational point from a given direction
-- Upstream: formal-conjectures statements/mo-313273.lean:0 (declaration OMA.S_mo_313273.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
-- Part 1: with R = 1/eps + 1 take z = round (q P - R e); the error is R e up to 1/2 in sup norm.
-- Part 2: P = (sqrt 2, sqrt 2), e = (1, -1); an error vector of norm < 1/2 has equal coordinates,
-- so it is never near the direction e, and errors of norm >= 1/2 beat C q^(1-a) for large q.

open OMA.S_mo_313273

lemma OMA.S_mo_313273.part1 (d : ℕ) (P e : Fin d → ℝ) (ε : ℝ) (he : ‖e‖ = 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
        ∃ z : Fin d → ℤ, nearDirection (scaledError P q z) e ε ∧
          ‖scaledError P q z‖ ≤ C := by
  have hR : 0 < 1 / ε := by positivity
  refine ⟨1 / ε + 1 + 1 / 2, by positivity, ?_⟩
  intro q _
  set R : ℝ := 1 / ε + 1 with hRdef
  refine ⟨fun i => round ((q : ℝ) * P i - R * e i), ?_⟩
  set D : Fin d → ℝ := scaledError P q (fun i => round ((q : ℝ) * P i - R * e i)) with hD
  have h1 : ‖D - R • e‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_
    intro i
    have : (D - R • e) i = ((q : ℝ) * P i - R * e i) - round ((q : ℝ) * P i - R * e i) := by
      simp [hD, scaledError]
      ring
    rw [this, Real.norm_eq_abs]
    exact abs_sub_round _
  have hRe : ‖R • e‖ = R := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : |‖D‖ - R| ≤ 1 / 2 := by
    have := abs_norm_sub_norm_le D (R • e)
    rw [hRe] at this
    linarith
  have hlow : R - 1 / 2 ≤ ‖D‖ := by
    have := (abs_le.1 h2).1
    linarith
  have hup : ‖D‖ ≤ R + 1 / 2 := by
    have := (abs_le.1 h2).2
    linarith
  have hDpos : 0 < ‖D‖ := by
    have : 0 < R - 1 / 2 := by
      rw [hRdef]
      linarith
    linarith
  refine ⟨⟨hDpos, ?_⟩, hup⟩
  have h3 : ‖D‖⁻¹ • D - e = ‖D‖⁻¹ • ((D - R • e) + (R - ‖D‖) • e) := by
    have h3' : (D - R • e) + (R - ‖D‖) • e = D - ‖D‖ • e := by
      rw [sub_smul]; abel
    rw [h3', smul_sub, smul_smul, inv_mul_cancel₀ hDpos.ne', one_smul]
  rw [h3, norm_smul, norm_inv, norm_norm]
  have h4 : ‖(D - R • e) + (R - ‖D‖) • e‖ ≤ 1 := by
    calc ‖(D - R • e) + (R - ‖D‖) • e‖ ≤ ‖D - R • e‖ + ‖(R - ‖D‖) • e‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := by
          refine add_le_add h1 ?_
          rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_sub_comm]
          exact h2
      _ = 1 := by norm_num
  have h5 : ‖D‖⁻¹ * ‖(D - R • e) + (R - ‖D‖) • e‖ ≤ ‖D‖⁻¹ := by
    have : 0 ≤ ‖D‖⁻¹ := inv_nonneg.2 hDpos.le
    nlinarith
  refine lt_of_le_of_lt h5 ?_
  rw [inv_lt_comm₀ hDpos hε]
  have : ε⁻¹ = 1 / ε := (one_div ε).symm
  rw [this]
  rw [hRdef] at hlow
  linarith

lemma OMA.S_mo_313273.part2 : ∃ P e : Fin 2 → ℝ, Irrational (P 0) ∧ Irrational (P 1) ∧ ‖e‖ = 1 ∧
      ∀ (a C : ℝ), 1 < a → 0 < C →
      ∃ N : ℕ, ∀ (q : ℕ) (z : Fin 2 → ℤ), N ≤ q →
        nearDirection (scaledError P q z) e (1/2) →
        C < (q : ℝ) ^ (a - 1) * ‖scaledError P q z‖ := by
  refine ⟨![Real.sqrt 2, Real.sqrt 2], ![1, -1], ?_, ?_, ?_, ?_⟩
  · simpa using irrational_sqrt_two
  · simpa using irrational_sqrt_two
  · apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_
      intro i
      fin_cases i <;> simp
    · have := norm_le_pi_norm (![1, -1] : Fin 2 → ℝ) 0
      simpa using this
  · intro a C ha hC
    have ht : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ (a - 1)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < a - 1)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_gt_atTop (2 * C))
    refine ⟨N, ?_⟩
    intro q z hq hnear
    set D : Fin 2 → ℝ := scaledError ![Real.sqrt 2, Real.sqrt 2] q z with hD
    obtain ⟨hDpos, hlt⟩ := hnear
    have hbig : 2 * C < (q : ℝ) ^ (a - 1) := hN q hq
    have hhalf : 1 / 2 ≤ ‖D‖ := by
      by_contra hcon
      have hcon' : ‖D‖ < 1 / 2 := not_le.1 hcon
      have h0 : |D 0| < 1 / 2 := lt_of_le_of_lt (by simpa using norm_le_pi_norm D 0) hcon'
      have h1 : |D 1| < 1 / 2 := lt_of_le_of_lt (by simpa using norm_le_pi_norm D 1) hcon'
      have e0 : D 0 = (q : ℝ) * Real.sqrt 2 - (z 0 : ℝ) := by
        rw [hD]; simp [scaledError]
      have e1 : D 1 = (q : ℝ) * Real.sqrt 2 - (z 1 : ℝ) := by
        rw [hD]; simp [scaledError]
      have hz : z 0 = z 1 := by
        have hz' : |((z 1 - z 0 : ℤ) : ℝ)| < 1 := by
          have : ((z 1 - z 0 : ℤ) : ℝ) = D 0 - D 1 := by
            rw [e0, e1]; push_cast; ring
          rw [this]
          have := abs_sub (D 0) (D 1)
          linarith
        have hz'' : |z 1 - z 0| < 1 := by exact_mod_cast hz'
        have := Int.abs_lt_one_iff.1 hz''
        omega
      have hD01 : D 0 = D 1 := by rw [e0, e1, hz]
      have c0 := norm_le_pi_norm (‖D‖⁻¹ • D - ![1, -1]) 0
      have c1 := norm_le_pi_norm (‖D‖⁻¹ • D - ![1, -1]) 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs] at c0 c1
      have c0' := (abs_lt.1 (lt_of_le_of_lt c0 hlt)).1
      have c1' := (abs_lt.1 (lt_of_le_of_lt c1 hlt)).2
      rw [hD01] at c0'
      simp at c1'
      linarith
    have hqpos : 0 < (q : ℝ) ^ (a - 1) := by linarith
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_313273.main := by
  exact ⟨OMA.S_mo_313273.part1, OMA.S_mo_313273.part2⟩
