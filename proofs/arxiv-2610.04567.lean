import OMAStatements.S_arxiv_2610_04567

namespace OMA.P_arxiv_2610_04567

open Polynomial Matrix OMA.S_arxiv_2610_04567

theorem charpoly_eq (N : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) (ht : N.trace = u + v)
    (hd : N.det = u * v) : N.charpoly = (X - C u) * (X - C v) := by
  rw [Matrix.charpoly_fin_two, ht, hd, C_add, C_mul]
  ring

theorem exist (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSingularValues M ((rPlus M + rMinus M) / 2) |(rPlus M - rMinus M) / 2| := by
  have hp : rPlus M ^ 2 = (M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hq : rMinus M ^ 2 = (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hp0 : 0 ≤ rPlus M := Real.sqrt_nonneg _
  have hq0 : 0 ≤ rMinus M := Real.sqrt_nonneg _
  refine ⟨?_, abs_nonneg _, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · apply charpoly_eq
    · rw [sq_abs, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      nlinarith
    · rw [sq_abs, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two]
      have h1 : (rPlus M + rMinus M) / 2 * ((rPlus M - rMinus M) / 2)
          = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by nlinarith
      rw [← h1]
      ring

theorem uniq (M : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ t₁ t₂ : ℝ)
    (hs : IsSingularValues M s₁ s₂) (ht : IsSingularValues M t₁ t₂) :
    s₁ = t₁ ∧ s₂ = t₂ := by
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨ht1, ht2, ht3⟩ := ht
  have h := hs3.symm.trans ht3
  have e0 := congrArg (Polynomial.eval 0) h
  have e1 := congrArg (Polynomial.eval 1) h
  simp only [eval_mul, eval_sub, eval_X, eval_C] at e0 e1
  have hsum : s₁ ^ 2 + s₂ ^ 2 = t₁ ^ 2 + t₂ ^ 2 := by nlinarith
  have hprod : s₁ * s₂ = t₁ * t₂ := by
    have h2 : (s₁ * s₂) ^ 2 = (t₁ * t₂) ^ 2 := by nlinarith
    have ha : 0 ≤ s₁ * s₂ := mul_nonneg (le_trans hs2 hs1) hs2
    have hb : 0 ≤ t₁ * t₂ := mul_nonneg (le_trans ht2 ht1) ht2
    exact (sq_eq_sq₀ ha hb).mp h2
  have hadd : s₁ + s₂ = t₁ + t₂ := by
    have h2 : (s₁ + s₂) ^ 2 = (t₁ + t₂) ^ 2 := by nlinarith
    exact (sq_eq_sq₀ (by linarith) (by linarith)).mp h2
  have hsub : s₁ - s₂ = t₁ - t₂ := by
    have h2 : (s₁ - s₂) ^ 2 = (t₁ - t₂) ^ 2 := by nlinarith
    exact (sq_eq_sq₀ (by linarith) (by linarith)).mp h2
  constructor <;> linarith

end OMA.P_arxiv_2610_04567

open OMA.S_arxiv_2610_04567 OMA.P_arxiv_2610_04567 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04567.main := by
  intro M
  refine ⟨exist M, fun s₁ s₂ hs => ?_⟩
  obtain ⟨h1, h2⟩ := uniq M s₁ s₂ _ _ hs (exist M)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hp0 : 0 ≤ rPlus M := Real.sqrt_nonneg _
  have hq0 : 0 ≤ rMinus M := Real.sqrt_nonneg _
  rcases le_total (rPlus M) (rMinus M) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring
