import OMAStatements.S_mo_114493
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  have hz0 : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ‖z 0‖ < 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact lt_of_le_of_lt (norm_le_pi_norm z 0) hz
  obtain ⟨g, hg, hsum⟩ := h 2 le_rfl 1 (fun _ z => 1 - z 0)
    (fun _ => ⟨by fun_prop, 2, fun z hz => by
      have h1 := hz0 z hz
      calc ‖1 - z 0‖ ≤ ‖(1:ℂ)‖ + ‖z 0‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith⟩)
    (fun z hz => ⟨0, by
      intro h0
      have h1 := hz0 z hz
      have h2 : z 0 = 1 := by linear_combination -h0
      rw [h2, norm_one] at h1
      exact lt_irrefl _ h1⟩)
  obtain ⟨-, M, hM⟩ := hg 0
  set c : ℝ := 2 * (max M 0 + 1) with hc
  have hcpos : 0 < c := by have := le_max_right M 0; rw [hc]; linarith
  have hcM : M < c := by have := le_max_left M 0; rw [hc]; linarith [le_max_right M 0]
  set t : ℝ := 1 - 1 / c with ht
  have hc1 : 1 < c := by have := le_max_right M 0; rw [hc]; linarith
  have h1c : 1 / c < 1 := by rw [div_lt_one hcpos]; exact hc1
  have h1cpos : 0 < 1 / c := by positivity
  have htabs : |t| < 1 := by rw [abs_lt]; constructor <;> linarith
  let z : Fin 2 → ℂ := fun i => if i = 0 then (t : ℂ) else 0
  have hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i
    fin_cases i
    · simp [z, Complex.norm_real]; exact htabs
    · simp [z]
  have hs := hsum z hz
  simp only [Fin.sum_univ_one] at hs
  have hz0' : z 0 = (t : ℂ) := by simp [z]
  rw [hz0'] at hs
  have hn := congrArg norm hs
  rw [norm_mul, norm_one] at hn
  have hnorm : ‖(1 : ℂ) - (t : ℂ)‖ = 1 / c := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    rw [ht]; ring
  rw [hnorm] at hn
  have hgz : ‖g 0 z‖ = c := by
    field_simp at hn
    linarith
  have := hM z hz
  linarith
