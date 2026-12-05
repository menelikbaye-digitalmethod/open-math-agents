import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R2
import Mathlib

open ZetaZeros Filter Asymptotics Topology

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_lt_R2.H1 := by
  intro M _ χ hcore
  obtain ⟨a, b, hb, hK, hc⟩ := hcore
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨(a:ℝ) / b, hK, fun T => if 0 < N (DirichletCharacter.LFunction χ) T (2 * T) then
      max ((a:ℝ) / b - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) / (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) 0 else 0, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
    have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
    have hj1 : 1 ≤ j := by
      have : 0 < j := by exact_mod_cast hj0
      omega
    have hjε : 1 / (j:ℝ) < ε := by
      rw [div_lt_iff₀ hj0]
      rw [div_lt_iff₀ hε] at hj
      linarith
    obtain ⟨T₀, hT₀⟩ := hc j hj1
    refine ⟨T₀, fun T hT => ?_⟩
    have hbd := hT₀ T hT
    rw [Real.dist_eq, sub_zero]
    try dsimp only
    split_ifs with hN
    · have hNR : (0:ℝ) < (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by exact_mod_cast hN
      have hbd' : (j:ℝ) * a * (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) ≤ (j:ℝ) * b * (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) + b * (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
        exact_mod_cast hbd
      have hr : (a:ℝ) / b - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) / (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) ≤ 1 / j := by
        rw [div_sub_div _ _ hbR.ne' hNR.ne', div_le_div_iff₀ (by positivity) hj0]
        nlinarith [hbd']
      rw [abs_of_nonneg (le_max_right _ _)]
      exact lt_of_le_of_lt (max_le hr (by positivity)) hjε
    · simpa using hε
  · intro T _
    try dsimp only
    split_ifs with hN
    · have hNR : (0:ℝ) < (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by exact_mod_cast hN
      have h1 : (a:ℝ) / b - max ((a:ℝ) / b - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) / (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) 0 ≤ (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) / (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
        have := le_max_left ((a:ℝ) / b - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) / (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) 0
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hNR.le
      rwa [div_mul_cancel₀ _ hNR.ne'] at h2
    · simp only [not_lt, Nat.le_zero] at hN
      rw [hN]
      simp
