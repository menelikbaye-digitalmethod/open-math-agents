import OMAStatements.S_mo_159897
import Mathlib

open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_159897.main := by
  intro h
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  obtain ⟨q, hq, hlim⟩ := h 2 (stdSimplex ℝ (Fin 2)) (fun _ => 1 / 2)
    (fun k i => if i = 0 then -Real.log 2 + 1 / ((k : ℝ) + 1) else -Real.log 2)
    (isClosed_stdSimplex ℝ (Fin 2)) (convex_stdSimplex _ _) (fun x hx => ⟨hx.1, hx.2⟩)
    ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
    (fun _ => by norm_num)
    (by
      intro x hx hne
      have h0 := hx.1 0
      have h1 := hx.1 1
      have hs := hx.2
      rw [Fin.sum_univ_two] at hs
      have hx1 : x 1 = 1 - x 0 := by linarith
      have hne0 : x 0 ≠ 2⁻¹ := by
        intro h2
        apply hne
        funext i
        fin_cases i
        · simp [h2]
        · simp [hx1, h2]; norm_num
      have hb := Real.binEntropy_lt_log_two.mpr hne0
      unfold OMA.S_mo_159897.entropy
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hlog, hx1]
      unfold Real.binEntropy at hb
      rw [Real.log_inv, Real.log_inv] at hb
      linarith)
    (by
      intro i
      rw [hlog]
      fin_cases i
      · simp only [Fin.zero_eta, if_true]
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (-Real.log 2)
        simpa using this
      · simp)
  have hq0 : ∀ k, q k 0 = 0 := by
    intro k
    obtain ⟨hk, hmax⟩ := hq k
    have h0 := hk.1 0
    have hs := hk.2
    rw [Fin.sum_univ_two] at hs
    have hm := hmax ![0, 1] ⟨fun i => by fin_cases i <;> simp, by simp⟩
    unfold OMA.S_mo_159897.score at hm
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hm
    simp at hm
    have hk1 : q k 1 = 1 - q k 0 := by linarith
    rw [hk1] at hm
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have : q k 0 * ((k : ℝ) + 1)⁻¹ ≤ 0 := by nlinarith
    have : q k 0 ≤ 0 := by
      by_contra hc
      have hc := not_le.mp hc
      have := mul_pos hc hpos
      linarith
    linarith
  have ht := (tendsto_pi_nhds.mp hlim) 0
  simp only [hq0] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this
