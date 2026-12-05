import OMAReductions.R_riemannZeta_simple_prop_lt_R2

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2.H1 := by
  intro h
  obtain ⟨a, b, hb, hlt, hcore⟩ := h
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨(a : ℝ) / (b : ℝ), hlt, fun T => if N riemannZeta T (2 * T) = 0 then 0 else
    max 0 ((a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ)), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨j, hj1, hjlt⟩ : ∃ j : ℕ, 1 ≤ j ∧ 1 / (j : ℝ) < ε := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n + 1, by omega, by simpa using hn⟩
    obtain ⟨T₀, hT₀⟩ := hcore j hj1
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    by_cases hN : N riemannZeta T (2 * T) = 0
    · rw [if_pos hN]
      simp only [Pi.one_apply, norm_one, mul_one, norm_zero]
      exact le_of_lt hε
    · rw [if_neg hN]
      have hnR : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have hcast : (j : ℝ) * (a : ℝ) * (N riemannZeta T (2 * T) : ℝ) ≤
          (j : ℝ) * (b : ℝ) * (Ns riemannZeta T (2 * T) : ℝ) +
            (b : ℝ) * (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast hT₀ T hT
      have hbound : (a : ℝ) / (b : ℝ) - (Ns riemannZeta T (2 * T) : ℝ) /
          (N riemannZeta T (2 * T) : ℝ) ≤ 1 / (j : ℝ) := by
        field_simp
        linarith only [hcast]
      simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_left (0 : ℝ) _)]
      exact max_le hε.le (hbound.trans hjlt.le)
  · intro T _hTpos
    dsimp only
    by_cases hN : N riemannZeta T (2 * T) = 0
    · rw [if_pos hN]
      have hn0 : (N riemannZeta T (2 * T) : ℝ) = 0 := by exact_mod_cast hN
      rw [hn0]
      simp
    · rw [if_neg hN]
      have hnR : (0 : ℝ) < (N riemannZeta T (2 * T) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      apply (le_div_iff₀ hnR).mp
      exact sub_le_comm.mp (le_max_right _ _)
