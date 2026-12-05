import OMAStatements.S_mo_205907

open Polynomial Polynomial.Chebyshev

noncomputable def Q2 (a b : ℝ) : ℝ[X] := C b - C a * X

lemma Q1 (a b x : ℝ) : (Q2 a b).eval x = b-a*x := by
  simp [Q2]

lemma Q0 (f : ℝ[X]) (a b : ℝ) :
    (f.comp (Q2 a b)).natDegree ≤ f.natDegree := by
  have ha : (Q2 a b).natDegree ≤ 1 := by
    unfold Q2
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left f.natDegree ha)

lemma Q3 (a : ℝ) (ha : 0 < a) (ha₁ : a < 1) (d : ℕ) :
    (2/a ≤ (T ℝ d).eval (1/a)) ↔
      ⌈Real.arcosh (2/a) / Real.arcosh (1/a)⌉₊ ≤ d := by
  have h₁ : 1 < 1/a := (lt_div_iff₀ ha).2 (by linarith)
  have h₂ : 1 ≤ 2/a := (le_div_iff₀ ha).2 (by linarith)
  have hp := Real.arcosh_pos h₁
  have ht : (T ℝ d).eval (1/a) = Real.cosh ((d:ℝ)*Real.arcosh (1/a)) := by
    simpa only [Real.cosh_arcosh h₁.le, Int.cast_natCast] using T_real_cosh (Real.arcosh (1/a)) d
  rw [Nat.ceil_le, div_le_iff₀ hp, ht]
  conv_lhs => lhs; rw [← Real.cosh_arcosh h₂]
  rw [Real.cosh_le_cosh, abs_of_nonneg (Real.arcosh_nonneg h₂), abs_of_nonneg (by positivity)]

theorem OMA.solution : type_of% @OMA.S_mo_205907.main := by
  intro a ha ha₁ d
  rw [← Q3 a ha ha₁ d]
  have h₁ : 1 ≤ 1/a := (le_div_iff₀ ha).2 (by linarith)
  constructor
  · rintro ⟨f,hdeg,hzero,hband⟩
    let P : ℝ[X] := C (2/a) * (1 - f.comp (Q2 a 1))
    have v1 : P.degree ≤ d := degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (max_le (by simp) ((Q0 f a 1).trans hdeg))))
    have v0 : ∀ t ∈ Set.Icc (-1) 1, |P.eval t| ≤ 1 := by
      intro t ht
      have hy := hband _ (by constructor <;> nlinarith [ht.1, ht.2] : 1-a*t ∈ Set.Icc (1-a) (1+a))
      have habs : |1-f.eval (1-a*t)| ≤ a/2 :=
        abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simp only [P, eval_mul, eval_C, eval_sub, eval_one, eval_comp, Q1]
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2/a)]
      exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by field_simp)
    have v2 : P.eval (1/a) = 2/a := by
      simp only [P, eval_mul, eval_C, eval_sub, eval_one, eval_comp, Q1,
        (by field_simp; ring : 1-a*(1/a) = 0), hzero,
        sub_zero, mul_one]
    have h := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) h₁ v1 v0
    change P.eval (1/a) ≤ (T ℝ d).eval (1/a) at h
    rwa [v2] at h
  · intro hd
    let D := (T ℝ d).eval (1/a)
    have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
    let f : ℝ[X] := 1 - C D⁻¹ * (T ℝ d).comp (Q2 (1/a) (1/a))
    refine ⟨f, ?_, ?_, ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans
        ((Q0 _ _ _).trans (by simp [natDegree_T]))))
    · simp only [f, eval_sub, eval_one, eval_mul, eval_C, eval_comp, Q1,
        mul_zero, sub_zero]
      change 1-D⁻¹*D = 0
      rw [inv_mul_cancel₀ hD.ne', sub_self]
    · intro x hx
      let t := 1/a-(1/a)*x
      have ht : a*t = 1-x := by dsimp [t]; field_simp
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨le_of_mul_le_mul_left (by rw [ht]; linarith [hx.2]) ha,
        le_of_mul_le_mul_left (by rw [ht]; linarith [hx.1]) ha⟩
      have hT := abs_eval_T_real_le_one (d:ℤ) ht1
      have hInv : D⁻¹ ≤ a/2 := by
        rw [inv_eq_one_div, div_le_iff₀ hD]
        linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ a/2 by positivity),
          show (2/a)*(a/2) = 1 by field_simp]
      have hErr : |D⁻¹*(T ℝ d).eval t| ≤ a/2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hD)]
        exact (mul_le_of_le_one_right (by positivity) hT).trans hInv
      simp only [f, eval_sub, eval_one, eval_mul, eval_C, eval_comp, Q1]
      change 1-D⁻¹*(T ℝ d).eval t ∈ Set.Icc (1-a/2) (1+a/2)
      constructor <;> linarith [(abs_le.mp hErr).1, (abs_le.mp hErr).2]
