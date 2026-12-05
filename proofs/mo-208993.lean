import OMAStatements.S_mo_208993
import Mathlib
open OMA.S_mo_208993

private noncomputable def metric (p u v : Total) : ℝ :=
  dot u.1.1 v.1.1 + Real.exp p.1.1.1 * dot u.1.2 v.1.2 + dot u.2 v.2

private lemma dot_nonneg (a : Plane) : 0 ≤ dot a a := by unfold dot; nlinarith [sq_nonneg a.1, sq_nonneg a.2]
private lemma dot_zero (a : Plane) (h : dot a a ≤ 0) : a = 0 := by
  unfold dot at h
  apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg a.1, sq_nonneg a.2]

theorem OMA.solution : type_of% @OMA.S_mo_208993.main := by
  refine ⟨metric, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; unfold metric; fun_prop
  · intros; unfold metric dot; ring
  · intros; simp [metric, dot]; ring
  · intros; simp [metric, dot, smul_eq_mul]; ring
  · intro p u hu; by_contra! hn
    have h₁ := dot_nonneg u.1.1
    have h₂ := dot_nonneg u.1.2
    have h₃ := dot_nonneg u.2
    have he := Real.exp_pos p.1.1.1
    have hp := mul_nonneg he.le h₂
    unfold metric at hn
    have ha := dot_zero u.1.1 (by linarith)
    have hb := dot_zero u.1.2 (by by_contra! h; linarith [mul_pos he h])
    have hc := dot_zero u.2 (by linarith)
    exact hu (Prod.ext (Prod.ext ha hb) hc)
  · intros; simp [metric, J, rot, dot]; ring
  · intros; simp [metric, vert, dot]
  · intros; simp [metric, vert, hor, dot]
  · refine ⟨0, ((1,0),0), (0,(1,0)), (0,(0,1)), ?_⟩
    simp [dHorizontal, metric, hor, J, rot, dot, smul_eq_mul]
