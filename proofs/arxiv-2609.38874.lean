import OMAStatements.S_arxiv_2609_38874
import Mathlib

-- Proposition 3.1, case (1), of arXiv:2609.38874, with (19)-(21). The Jacobian at (1, 1) is
-- [[a, b], [1, -1]] with a = r p - r B q / (1 + B) - r X / Y - r and b = -(s r X / Y), where
-- Y = 1 - (s + 1) X; this is the chain rule with d/dx x^p = p at x = 1. Trace and determinant
-- are then identities of rational functions, and for p ≤ 1 every summand has a sign. A root of
-- the characteristic equation with nonnegative real part is excluded by its real and imaginary
-- parts.

namespace OMA.Proof_arxiv_2609_38874

open OMA.S_arxiv_2609_38874

theorem main_proof : ∀ p q X B s r : ℝ, 0 < p → 0 ≤ q → 0 < X → X < 1 / (s + 1) → 0 ≤ B → 0 < s →
    s < r → r < s + 1 →
    field p q X B s r ![1, 1] = 0 ∧
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (field p q X B s r) (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
        ![1, 1] ∧
      J.trace = -(1 / ((1 + B) * (1 - (s + 1) * X))) *
        (B * q * r * (1 - (s + 1) * X) +
          r * (1 + B) * ((1 / r + 1 - p) * (1 - (s + 1) * X) + X)) ∧
      J.det = r / ((1 + B) * (1 - (s + 1) * X)) *
        (B * q * (1 - (s + 1) * X) + (B + 1) * (1 - p * (1 - (s + 1) * X))) ∧
      (p ≤ 1 → J.trace < 0 ∧ 0 < J.det ∧
        ∀ μ : ℂ, μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 → μ.re < 0) := by
  intro p q X B s r hp hq hX hX1 hB hs hsr hr1
  have hs1 : 0 < s + 1 := by linarith
  have hY : 0 < 1 - (s + 1) * X := by
    rw [lt_div_iff₀ hs1] at hX1
    linarith
  have hr : 0 < r := by linarith
  have hB1 : 0 < 1 + B := by linarith
  generalize hYdef : 1 - (s + 1) * X = Y at hY ⊢
  have hYX : 1 / X - 1 - s = Y / X := by
    rw [← hYdef]
    field_simp
    ring
  have hY1 : Y < 1 := by
    rw [← hYdef]
    nlinarith
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · have : r * (1 + B) * X / Y * (1 : ℝ) ^ p / (1 + B * (1 : ℝ) ^ q) * (1 / X - 1 - s * 1)
          - r * 1 = 0 := by
        rw [Real.one_rpow, Real.one_rpow, mul_one s, hYX]
        field_simp
        ring
      simpa [field, hYdef] using this
    · simp [field]
  have htr : Matrix.trace !![r * p - r * B * q / (1 + B) - r * X / Y - r, -(s * r * X / Y); 1, -1]
      = -(1 / ((1 + B) * Y)) * (B * q * r * Y + r * (1 + B) * ((1 / r + 1 - p) * Y + X)) := by
    rw [Matrix.trace_fin_two_of]
    field_simp
    ring
  have hdet : Matrix.det !![r * p - r * B * q / (1 + B) - r * X / Y - r, -(s * r * X / Y); 1, -1]
      = r / ((1 + B) * Y) * (B * q * Y + (B + 1) * (1 - p * Y)) := by
    rw [Matrix.det_fin_two_of]
    have : X = (1 - Y) / (s + 1) := by
      rw [← hYdef]
      field_simp
      ring
    rw [this]
    field_simp
    ring
  refine ⟨!![r * p - r * B * q / (1 + B) - r * X / Y - r, -(s * r * X / Y); 1, -1],
    ?_, htr, hdet, ?_⟩
  · have h0 : HasFDerivAt (fun v : Fin 2 → ℝ => v 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) ![1, 1] :=
      hasFDerivAt_apply 0 _
    have h1 : HasFDerivAt (fun v : Fin 2 → ℝ => v 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) ![1, 1] :=
      hasFDerivAt_apply 1 _
    have hxp : HasDerivAt (fun x : ℝ => x ^ p) (p * (1 : ℝ) ^ (p - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have hxq : HasDerivAt (fun x : ℝ => x ^ q) (q * (1 : ℝ) ^ (q - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have hden := (hxq.const_mul B).const_add 1
    have hnum := hxp.const_mul (r * (1 + B) * X / Y)
    have hG := hnum.div hden (by simpa using hB1.ne')
    have hfrac := hG.comp_hasFDerivAt_of_eq (![1, 1] : Fin 2 → ℝ) h0 (by simp)
    have hlin := ((hasFDerivAt_const (1 / X) (![1, 1] : Fin 2 → ℝ)).sub h0).sub (h1.const_mul s)
    have hf := (hfrac.mul hlin).sub (h0.const_mul r)
    have hg := h0.sub h1
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    · have e : (fun v : Fin 2 → ℝ => field p q X B s r v 0) = fun v : Fin 2 → ℝ =>
          r * (1 + B) * X / Y * v 0 ^ p / (1 + B * v 0 ^ q) * (1 / X - v 0 - s * v 1) - r * v 0 := by
        funext v
        simp [field, hYdef]
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      refine hf.congr_fderiv ?_
      ext v
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hs' : s = (1 - Y) / X - 1 := by
        rw [← hYdef]
        field_simp
        ring
      rw [hs']
      field_simp
      ring
    · have e : (fun v : Fin 2 → ℝ => field p q X B s r v 1) = fun v : Fin 2 → ℝ => v 0 - v 1 := by
        funext v
        simp [field]
      simp only [Fin.mk_one, Fin.isValue]
      rw [e]
      refine hg.congr_fderiv ?_
      ext v
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · intro hp1
    rw [htr, hdet]
    have hT : -(1 / ((1 + B) * Y)) * (B * q * r * Y + r * (1 + B) * ((1 / r + 1 - p) * Y + X))
        < 0 := by
      have h1 : 0 < 1 / ((1 + B) * Y) := by positivity
      have h2 : 0 < 1 / r := by positivity
      have h3 : 0 ≤ B * q * r * Y := by positivity
      have h4 : 0 < (1 / r + 1 - p) * Y + X := by
        have : 0 < (1 / r + 1 - p) * Y := mul_pos (by linarith) hY
        linarith
      have h5 : 0 < r * (1 + B) * ((1 / r + 1 - p) * Y + X) := by positivity
      nlinarith
    have hD : 0 < r / ((1 + B) * Y) * (B * q * Y + (B + 1) * (1 - p * Y)) := by
      have h1 : 0 < r / ((1 + B) * Y) := by positivity
      have h3 : 0 ≤ B * q * Y := by positivity
      have h4 : 0 < 1 - p * Y := by nlinarith
      have h5 : 0 < (B + 1) * (1 - p * Y) := by positivity
      exact mul_pos h1 (by linarith)
    refine ⟨hT, hD, ?_⟩
    generalize -(1 / ((1 + B) * Y)) * (B * q * r * Y + r * (1 + B) * ((1 / r + 1 - p) * Y + X))
      = T at hT
    generalize r / ((1 + B) * Y) * (B * q * Y + (B + 1) * (1 - p * Y)) = D at hD
    intro μ hμ
    have hre := congrArg Complex.re hμ
    have him := congrArg Complex.im hμ
    simp [pow_two] at hre him
    by_contra hneg
    rw [not_lt] at hneg
    by_cases hi : μ.im = 0
    · rw [hi] at hre
      nlinarith [mul_nonneg hneg (neg_pos.mpr hT).le, mul_self_nonneg μ.re]
    · have : (2 * μ.re - T) * μ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact hi h

end OMA.Proof_arxiv_2609_38874

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38874.main := by
  exact OMA.Proof_arxiv_2609_38874.main_proof
