import OMAStatements.S_arxiv_2603_26921
import Mathlib

-- Proposition 1 of arXiv:2603.26921. Put N = N∞(V); the voltage equation becomes f(V) = I with
-- f(V) = g_Ca M∞(V)(V - V_Ca) + g_K N∞(V)(V - V_K) + g_L (V - V_L). Both gates are nonnegative, so
-- f(V) ≥ g_L (V - V_L) above all reversal potentials and f(V) ≤ g_L (V - V_L) below them; the
-- intermediate value theorem between two explicit points gives the root.

namespace OMA.Proof_arxiv_2603_26921

open OMA.S_arxiv_2603_26921

theorem gate_nonneg (a b x : ℝ) : 0 ≤ gate a b x := by
  unfold gate
  have := Real.neg_one_lt_tanh ((x - a) / b)
  linarith

end OMA.Proof_arxiv_2603_26921

open OMA.S_arxiv_2603_26921 OMA.Proof_arxiv_2603_26921 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26921.main := by
  intro C φ gCa gK gL VCa VK VL V₁ V₂ V₃ V₄ I hC hCa hK hL _ _
  set f : ℝ → ℝ := fun V =>
    gCa * gate V₁ V₂ V * (V - VCa) + gK * gate V₃ V₄ V * (V - VK) + gL * (V - VL) with hf
  have hcont : Continuous f := by
    have h1 : Continuous (fun V : ℝ => gate V₁ V₂ V) := by
      unfold gate
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact Continuous.div_const (continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) (fun x => (Real.cosh_pos _).ne'))) 2
    have h2 : Continuous (fun V : ℝ => gate V₃ V₄ V) := by
      unfold gate
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact Continuous.div_const (continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) (fun x => (Real.cosh_pos _).ne'))) 2
    simp only [hf]
    fun_prop
  set a : ℝ := min (min VCa VK) (min VL (VL + I / gL)) with ha
  set b : ℝ := max (max VCa VK) (max VL (VL + I / gL)) with hb
  have ha1 : a ≤ VCa := (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : a ≤ VK := (min_le_left _ _).trans (min_le_right _ _)
  have ha3 : a ≤ VL := (min_le_right _ _).trans (min_le_left _ _)
  have ha4 : a ≤ VL + I / gL := (min_le_right _ _).trans (min_le_right _ _)
  have hb1 : VCa ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : VK ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : VL ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb4 : VL + I / gL ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hI : gL * (VL + I / gL - VL) = I := by field_simp; ring
  have hfa : f a ≤ I := by
    have e1 : gCa * gate V₁ V₂ a * (a - VCa) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCa.le (gate_nonneg _ _ _)) (by linarith)
    have e2 : gK * gate V₃ V₄ a * (a - VK) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK.le (gate_nonneg _ _ _)) (by linarith)
    have e3 : gL * (a - VL) ≤ gL * (VL + I / gL - VL) :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    simp only [hf]
    linarith
  have hfb : I ≤ f b := by
    have e1 : 0 ≤ gCa * gate V₁ V₂ b * (b - VCa) :=
      mul_nonneg (mul_nonneg hCa.le (gate_nonneg _ _ _)) (by linarith)
    have e2 : 0 ≤ gK * gate V₃ V₄ b * (b - VK) :=
      mul_nonneg (mul_nonneg hK.le (gate_nonneg _ _ _)) (by linarith)
    have e3 : gL * (VL + I / gL - VL) ≤ gL * (b - VL) :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    simp only [hf]
    linarith
  obtain ⟨V, -, hV⟩ := intermediate_value_Icc (ha1.trans hb1) hcont.continuousOn ⟨hfa, hfb⟩
  refine ⟨V, gate V₃ V₄ V, ?_, ?_⟩
  · unfold dV
    have : -gCa * gate V₁ V₂ V * (V - VCa) - gK * gate V₃ V₄ V * (V - VK) - gL * (V - VL) + I
        = 0 := by
      simp only [hf] at hV
      linarith
    rw [this, zero_div]
  · unfold dN
    simp
