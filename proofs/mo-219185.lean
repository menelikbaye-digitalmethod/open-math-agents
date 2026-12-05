import OMAStatements.S_mo_219185
import Mathlib
open OMA.S_mo_219185 MeasureTheory Set
noncomputable section
private def F (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2 + 4*p.2^2/(1+(p.2-2)^2)
private lemma evalE (a b : ℝ) : energy F a b = F (1, a) := by
  simp [energy, square, Measure.real, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
    Real.volume_Ioo]
private lemma nc (a : ℝ) : nonconst (trial a 0) := by
  refine ⟨(1/4,1/2), ?_, (3/4,1/2), ?_, ?_⟩
  · norm_num [square, Set.mem_prod, Set.mem_Ioo]
  · norm_num [square, Set.mem_prod, Set.mem_Ioo]
  · simp [trial]; norm_num
 theorem OMA.solution : type_of% @OMA.S_mo_219185.main := by
  refine ⟨F, ?_, ?_, 0, 3, by unfold trial; fun_prop, by unfold trial; fun_prop, nc _, nc _, ?_, ?_, ?_⟩
  · unfold F
    fun_prop (disch := (intro p; positivity))
  · intro p
    unfold F
    have h : 0 < 1+(p.2-2)^2 := by positivity
    constructor
    · linarith [div_nonneg (show 0 ≤ 4*p.2^2 by positivity) h.le]
    · have hb : 4*p.2^2/(1+(p.2-2)^2) ≤ 4*p.2^2 := (div_le_iff₀ h).2 (by nlinarith [mul_nonneg (sq_nonneg p.2) (sq_nonneg (p.2-2))])
      nlinarith [sq_nonneg p.1]
  · intro a b
    rw [evalE, evalE]
    simp [F]
    have h : 0 ≤ 4*a^2/(1+(a-2)^2) := div_nonneg (by positivity) (by positivity)
    nlinarith [sq_nonneg a]
  · norm_num [evalE, F]
  · intro c d
    simp only [evalE, F]
    have g := (hasDerivAt_const (0:ℝ) (3:ℝ)).add ((hasDerivAt_id (0:ℝ)).mul_const c)
    have g2 := g.pow 2
    have q := ((g.sub_const 2).pow 2).const_add 1
    have H := (g2.const_add ((1:ℝ)^2)).add ((g2.const_mul 4).div q (by norm_num))
    exact H.congr_deriv (by norm_num [Pi.add_apply, id] <;> ring)
