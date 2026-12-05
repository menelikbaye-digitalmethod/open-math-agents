import OMAStatements.S_mo_422941
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_422941.main := by
  intro w hw3 hw1
  have h : w ^ 2 + w + 1 = 0 := by
    have h0 : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hw1
    · exact h1
  obtain ⟨x, hx⟩ : ∃ x : OMA.S_mo_422941.SL2, x.1 = !![1, 1; 0, 1] :=
    ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : OMA.S_mo_422941.SL2, y.1 = !![1, 0; -w, 1] :=
    ⟨⟨!![1, 0; -w, 1], by simp [Matrix.det_fin_two]⟩, rfl⟩
  have hxm : x ∈ OMA.S_mo_422941.groupLift w := Subgroup.subset_closure (Or.inl hx)
  have hym : y ∈ OMA.S_mo_422941.groupLift w := Subgroup.subset_closure (Or.inr hy)
  have hxi := Subgroup.inv_mem _ hxm
  have hyi := Subgroup.inv_mem _ hym
  have ha : (y * x⁻¹ * x⁻¹ * y⁻¹ * x * y⁻¹ * y⁻¹).1 = !![5, -(2*w+1); -(4*w+2), -1] := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hx, hy,
      Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · linear_combination (-4 : ℂ) * h
    · ring
    · linear_combination (4 * w + 2) * h
    · linear_combination (2 : ℂ) * h
  have hb : (y⁻¹ * x * y⁻¹ * x * x * y⁻¹ * x⁻¹ * y).1 = !![-(2*w+1), 4; 2, 6*w+3] := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hx, hy,
      Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · linear_combination (2 * w + 2) * h
    · linear_combination (-2 : ℂ) * h
    · linear_combination (2 * w ^ 2 + 4 * w - 2) * h
    · linear_combination (-2 * w - 2) * h
  have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, hs3]; push_cast; ring
  set s := Real.sqrt 3 with hsdef
  refine ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ hym hxi) hxi) hyi) hxm) hyi) hyi,
    _, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hyi hxm) hyi) hxm) hxm) hyi) hxi) hym,
    ?_, ?_, ?_⟩
  · refine ⟨16, by norm_num, ?_⟩
    rw [ha, Matrix.trace_fin_two]; simp; norm_num
  · rintro ⟨r, hr, hr2⟩
    rw [hb, Matrix.trace_fin_two] at hr2
    simp at hr2
    have h12 : ((r : ℝ) : ℂ) = ((-12 : ℝ) : ℂ) := by
      rw [← hr2]; push_cast; linear_combination 16 * h
    have := Complex.ofReal_injective h12
    linarith
  · refine ⟨0, 2 * w + 1, {q | 0 < q.2 ∧ (q.1 - (3 + s) / 6) * (q.1 - (3 - s) / 6) + q.2 ^ 2 = 0},
      {q | 0 < q.2 ∧ (q.1 - (-1 + s / 3)) * (q.1 - (-1 - s / 3)) + q.2 ^ 2 = 0}, ?_, ?_, ?_, ?_⟩
    · intro hd
      have h3 : (2 * w + 1) ^ 2 = -3 := by linear_combination 4 * h
      rw [hd] at h3; norm_num at h3
    · left
      refine ⟨(3 + s) / 6, (3 - s) / 6, ?_, ?_, ?_, rfl⟩
      · intro e; linarith
      · unfold OMA.S_mo_422941.fixesFinite; rw [ha]; simp; push_cast
        linear_combination (4*s^2*w/9 + 2*s^2/9 + 8*s*w/3 + 4*s/3 + 4*w + 2) * h + (-w/3 - 1/6) * hs
      · unfold OMA.S_mo_422941.fixesFinite; rw [ha]; simp; push_cast
        linear_combination (4*s^2*w/9 + 2*s^2/9 - 8*s*w/3 - 4*s/3 + 4*w + 2) * h + (-w/3 - 1/6) * hs
    · left
      refine ⟨-1 + s / 3, -1 - s / 3, ?_, ?_, ?_, rfl⟩
      · intro e; linarith
      · unfold OMA.S_mo_422941.fixesFinite; rw [hb]; simp; push_cast
        linear_combination (8 - 8*s^2/9) * h + (2/3 : ℂ) * hs
      · unfold OMA.S_mo_422941.fixesFinite; rw [hb]; simp; push_cast
        linear_combination (8 - 8*s^2/9) * h + (2/3 : ℂ) * hs
    · rw [Set.disjoint_left]
      rintro ⟨t, k⟩ ⟨hk, hL⟩ ⟨_, hK⟩
      simp only at hk hL hK
      nlinarith [sq_nonneg t, hs3, sq_nonneg k]
