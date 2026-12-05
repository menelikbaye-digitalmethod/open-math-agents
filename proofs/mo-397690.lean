import OMAStatements.S_mo_397690

namespace OMA.P_mo_397690

open MvPolynomial OMA.S_mo_397690

theorem eval_f (c : ℂ) (p : Fin 4 → ℂ) :
    eval p (f c) =
      p 2 * p 0 ^ 6 - p 2 * p 1 ^ 5 + p 1 * p 2 ^ 4 + p 3 ^ 2 + c * p 0 ^ 4 * p 1 ^ 3 := by
  simp [f]

theorem eval_d0 (c : ℂ) (p : Fin 4 → ℂ) :
    eval p (pderiv 0 (f c)) = 6 * p 2 * p 0 ^ 5 + 4 * c * p 0 ^ 3 * p 1 ^ 3 := by
  simp [f]; ring

theorem eval_d1 (c : ℂ) (p : Fin 4 → ℂ) :
    eval p (pderiv 1 (f c)) = -(5 * p 2 * p 1 ^ 4) + p 2 ^ 4 + 3 * c * p 0 ^ 4 * p 1 ^ 2 := by
  simp [f]; ring

theorem eval_d2 (c : ℂ) (p : Fin 4 → ℂ) :
    eval p (pderiv 2 (f c)) = p 0 ^ 6 - p 1 ^ 5 + 4 * p 1 * p 2 ^ 3 := by
  simp [f]; ring

theorem eval_d3 (c : ℂ) (p : Fin 4 → ℂ) : eval p (pderiv 3 (f c)) = 2 * p 3 := by
  simp [f]

theorem f_homog (c : ℂ) : IsWeightedHomogeneous coordWeights (f c) 38 := by
  have hx : ∀ i, IsWeightedHomogeneous coordWeights (X i : MvPolynomial (Fin 4) ℂ)
      (coordWeights i) := fun i => isWeightedHomogeneous_X ℂ coordWeights i
  have t1 : IsWeightedHomogeneous coordWeights (X 2 * X 0 ^ 6 : MvPolynomial (Fin 4) ℂ) 38 := by
    simpa [coordWeights] using (hx 2).mul ((hx 0).pow 6)
  have t2 : IsWeightedHomogeneous coordWeights (X 2 * X 1 ^ 5 : MvPolynomial (Fin 4) ℂ) 38 := by
    simpa [coordWeights] using (hx 2).mul ((hx 1).pow 5)
  have t3 : IsWeightedHomogeneous coordWeights (X 1 * X 2 ^ 4 : MvPolynomial (Fin 4) ℂ) 38 := by
    simpa [coordWeights] using (hx 1).mul ((hx 2).pow 4)
  have t4 : IsWeightedHomogeneous coordWeights (X 3 ^ 2 : MvPolynomial (Fin 4) ℂ) 38 := by
    simpa [coordWeights] using (hx 3).pow 2
  have t5 : IsWeightedHomogeneous coordWeights
      (C c * X 0 ^ 4 * X 1 ^ 3 : MvPolynomial (Fin 4) ℂ) 38 := by
    simpa [coordWeights] using
      ((isWeightedHomogeneous_C coordWeights c).mul ((hx 0).pow 4)).mul ((hx 1).pow 3)
  unfold f
  exact (((t1.sub t2).add t3).add t4).add t5

/-- The four partial derivatives of `f 1` vanish only at the origin. -/
theorem core (x y z w : ℂ)
    (h1 : 6 * z * x ^ 5 + 4 * x ^ 3 * y ^ 3 = 0)
    (h2 : -(5 * z * y ^ 4) + z ^ 4 + 3 * x ^ 4 * y ^ 2 = 0)
    (h3 : x ^ 6 - y ^ 5 + 4 * y * z ^ 3 = 0)
    (h4 : 2 * w = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have hw : w = 0 := by linear_combination h4 / 2
  by_cases hx : x = 0
  · subst hx
    have h5 : z * y ^ 5 = 0 := by linear_combination (z * h3 - 4 * y * h2) / 19
    rcases mul_eq_zero.mp h5 with hz | hy5
    · subst hz
      have hy5 : y ^ 5 = 0 := by linear_combination -h3
      exact ⟨rfl, (pow_eq_zero_iff (by norm_num)).mp hy5, rfl, hw⟩
    · have hy : y = 0 := (pow_eq_zero_iff (by norm_num)).mp hy5
      subst hy
      have hz4 : z ^ 4 = 0 := by linear_combination h2
      exact ⟨rfl, rfl, (pow_eq_zero_iff (by norm_num)).mp hz4, hw⟩
  · exfalso
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
    have e1 : 3 * z * x ^ 2 + 2 * y ^ 3 = 0 := by
      have h : x ^ 3 * (3 * z * x ^ 2 + 2 * y ^ 3) = 0 := by linear_combination h1 / 2
      exact (mul_eq_zero.mp h).resolve_left hx3
    have q1 : 27 * x ^ 12 - 27 * x ^ 6 * y ^ 5 - 32 * y ^ 10 = 0 := by
      linear_combination 27 * x ^ 6 * h3 -
        4 * y * (4 * y ^ 6 - 6 * y ^ 3 * z * x ^ 2 + 9 * z ^ 2 * x ^ 4) * e1
    have q2 : y ^ 2 * (243 * x ^ 12 + 270 * x ^ 6 * y ^ 5 + 16 * y ^ 10) = 0 := by
      linear_combination 81 * x ^ 8 * h2 -
        (27 * (z * x ^ 2) ^ 3 - 18 * (z * x ^ 2) ^ 2 * y ^ 3 + 12 * (z * x ^ 2) * y ^ 6 -
          8 * y ^ 9 - 135 * x ^ 6 * y ^ 4) * e1
    by_cases hy : y = 0
    · subst hy
      have h12 : x ^ 12 = 0 := by linear_combination q1 / 27
      exact hx ((pow_eq_zero_iff (by norm_num)).mp h12)
    · have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
      have q2' : 243 * x ^ 12 + 270 * x ^ 6 * y ^ 5 + 16 * y ^ 10 = 0 :=
        (mul_eq_zero.mp q2).resolve_left hy2
      have r : y ^ 5 * (27 * x ^ 6 + 16 * y ^ 5) = 0 := by
        linear_combination (q2' - 9 * q1) / 19
      rcases mul_eq_zero.mp r with hB | hAB
      · exact hy ((pow_eq_zero_iff (by norm_num)).mp hB)
      · have hB2 : y ^ 10 = 0 := by
          linear_combination ((27 * x ^ 6 - 43 * y ^ 5) * hAB - 27 * q1) / 176
        exact hy ((pow_eq_zero_iff (by norm_num)).mp hB2)

theorem qs_one : QuasiSmooth (f 1) := by
  intro p hp _
  by_contra hcon
  have hall : ∀ i, eval p (pderiv i (f 1)) = 0 := fun i => by
    by_contra hne
    exact hcon ⟨i, hne⟩
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  have h3 := hall 3
  rw [eval_d0] at h0
  rw [eval_d1] at h1
  rw [eval_d2] at h2
  rw [eval_d3] at h3
  obtain ⟨hx, hy, hz, hw⟩ := core (p 0) (p 1) (p 2) (p 3) (by linear_combination h0)
    (by linear_combination h1) h2 h3
  apply hp
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hw

/-- Control: for `c = 0` the point `(1, 1, 0, 0)` is a nonzero critical point (as noted in the
question), so `QuasiSmooth` is not vacuous. -/
theorem controls_not_qs_zero : ¬ QuasiSmooth (f 0) := by
  intro h
  have hp : (![1, 1, 0, 0] : Fin 4 → ℂ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  obtain ⟨i, hi⟩ := h ![1, 1, 0, 0] hp (by simp [eval_f])
  apply hi
  fin_cases i <;> simp [eval_d0, eval_d1, eval_d2, eval_d3]

/-- Control: `f 1` is nonzero, so the weighted homogeneity of degree `38` is not vacuous, and
`37` is not a degree of homogeneity. -/
theorem controls_not_homog37 : ¬ IsWeightedHomogeneous coordWeights (f 1) 37 := by
  intro h
  have hne : f 1 ≠ 0 := by
    intro h0
    have := eval_f 1 ![0, 0, 0, 1]
    simp [h0] at this
  have := (f_homog 1).inj_right hne h
  omega

end OMA.P_mo_397690

theorem OMA.solution : type_of% @OMA.S_mo_397690.main := by
  exact ⟨1, one_ne_zero, OMA.P_mo_397690.f_homog 1, OMA.P_mo_397690.qs_one⟩
