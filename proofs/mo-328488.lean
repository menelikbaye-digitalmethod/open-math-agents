import OMAStatements.S_mo_328488
import Mathlib

open Complex Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := by
  intro h
  have hph : OMA.S_mo_328488.phase 4 = I := by
    unfold OMA.S_mo_328488.phase
    rw [show 2 * (Real.pi : ℂ) / ((4 : ℕ) : ℂ) * I = Real.pi / 2 * I by push_cast; ring]
    exact exp_pi_div_two_mul_I
  have hc : exp ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [show (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; field_simp]
    exact exp_two_pi_mul_I
  have hs : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [this]; push_cast; ring
  let u : Fin 4 → ℂ := ![1, 1, 1, -1]
  let U : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := fun k => u k • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hU : ∀ k, U k ^ 4 = 1 := by
    intro k
    simp only [U, smul_pow, one_pow]
    fin_cases k <;> simp [u] <;> norm_num
  have hF : ∀ l : Fin 4, ((exp ((Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) * I) /
        ((Real.sqrt (4 : ℕ) : ℝ) : ℂ)) • (∑ k : Fin 4, OMA.S_mo_328488.phase 4 ^ (k.val * l.val) • U k)) ^ 4 = 1 := by
    intro l
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4, hc, hs, hph]
    simp only [U, smul_smul, ← Finset.sum_smul, smul_pow, one_pow]
    fin_cases l <;> simp [Fin.sum_univ_four, u] <;> ring_nf <;> simp [I_sq] <;> norm_num
  obtain ⟨P, hPP, _, h1, _⟩ := h 4 (by norm_num) (1 / 2) U (by norm_num) hU hF
  have hU1 : U ⟨1, by omega⟩ = 1 := by simp [U, u]
  rw [hU1] at h1
  have hD : diagonal (fun j : Fin 4 => OMA.S_mo_328488.phase 4 ^ j.val) = 1 := by
    have : Pᴴ * (P * diagonal (fun j : Fin 4 => OMA.S_mo_328488.phase 4 ^ j.val) * Pᴴ) * P
        = Pᴴ * 1 * P := by rw [← h1]
    rw [Matrix.mul_one, hPP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.one_mul,
      Matrix.mul_assoc, hPP, Matrix.mul_one] at this
    exact this
  have := congrFun (congrFun hD 1) 1
  rw [hph] at this
  simp at this
  have h2 := congrArg Complex.im this
  simp at h2
