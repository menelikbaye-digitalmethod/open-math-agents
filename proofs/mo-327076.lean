import OMAStatements.S_mo_327076
import Mathlib
open OMA.S_mo_327076 MeasureTheory Filter Topology
private lemma component (a b h t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, Real.exp (-(((x-a)^2+(h-b)^2)/(4*t)))) / Real.sqrt (4*Real.pi*t) = Real.exp (-((h-b)^2/(4*t))) := by
  have eqn (x : ℝ) : -(((x-a)^2+(h-b)^2)/(4*t)) = -((h-b)^2/(4*t)) + (-(1/(4*t))*(x-a)^2) := by ring
  simp_rw [eqn, Real.exp_add]
  rw [integral_const_mul]
  have sh := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-(1/(4*t))*y^2)) a
  rw [sh, integral_gaussian]
  have he : Real.pi / (1 / (4*t)) = 4*Real.pi*t := by field_simp
  rw [he, mul_div_cancel_right₀ _ (by positivity)]
private lemma formula (s : Finset ℝ) (a b t : ℝ) (ht : 0 < t) : gaussian s a b t = ∑ i ∈ s, Real.exp (-((i-b)^2/(4*t))) := by simp only [gaussian, component a b _ t ht]
private lemma bound (s : Finset ℝ) (a b t : ℝ) (ht : 0 < t) : gaussian s a b t ≤ s.card := by
  rw [formula _ _ _ _ ht]
  calc
    _ ≤ ∑ i ∈ s, (1:ℝ) := Finset.sum_le_sum fun i _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    _ = _ := by simp
private lemma upper (s : Finset ℝ) : BddAbove {v | ∃ a b t : ℝ, 0 < t ∧ v = gaussian s a b t} := by
  refine ⟨s.card, ?_⟩
  rintro v ⟨a,b,t,ht,rfl⟩
  exact bound _ _ _ _ ht
private lemma one : entropy {0} = 1 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_,0,0,1,by norm_num,rfl⟩
    · rintro v ⟨a,b,t,ht,rfl⟩
      simpa using bound {0} a b t ht
  · apply le_csSup (upper _)
    exact ⟨0,0,1,by norm_num,by rw [formula _ _ _ _ (by norm_num)]; simp⟩
theorem OMA.solution : type_of% @OMA.S_mo_327076.main := by
  classical
  let d (j : ℕ) : ℝ := j+1
  have hd (j) : 0 < d j := by dsimp [d]; positivity
  refine ⟨fun j => {0,d j}, {0}, by simp, fun j => by simp, ?_, ?_⟩
  · intro R
    obtain ⟨N,hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with j hj p hp
    have hh : R < d j := by dsimp [d]; have := (Nat.cast_le.mpr hj : (N:ℝ) ≤ j); linarith
    have hn : p.2 ≠ d j := by have := le_abs_self p.2; linarith
    simp [surface, hn]
  · intro H
    have hh (j : ℕ) : 1 + Real.exp (-1 / 4) ≤ entropy {0,d j} := by
      apply le_csSup (upper _)
      refine ⟨0,0,(d j)^2,sq_pos_of_pos (hd j),?_⟩
      rw [formula _ _ _ _ (sq_pos_of_pos (hd j))]
      have he : -(d j ^2 / (4 * d j ^ 2)) = -1/4 := by field_simp [ne_of_gt (hd j)]
      simp [ne_of_lt (hd j), he]
    have hh' := le_of_tendsto_of_tendsto' tendsto_const_nhds H hh
    rw [one] at hh'
    linarith [Real.exp_pos (-1/4)]
