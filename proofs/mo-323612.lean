import OMAStatements.S_mo_323612
import Mathlib

lemma allzero_real (s a1 b1 a2 b2 a3 b3 c1 d1 c2 d2 c3 d3 p q : ℝ)
    (hs : 0 ≤ s) (hp : p ≤ 0) (hps : p < 0 ∨ 0 < s)
    (e0r : a1 - c1 = p * a1 - q * b1) (e0i : b1 - d1 = p * b1 + q * a1)
    (e1r : -c2 = p * a2 - q * b2) (e1i : -d2 = p * b2 + q * a2)
    (e2r : a3 - c3 = p * a3 - q * b3) (e2i : b3 - d3 = p * b3 + q * a3)
    (e3r : (2 + s) * a1 - 2 * a2 = p * c1 - q * d1)
    (e3i : (2 + s) * b1 - 2 * b2 = p * d1 + q * c1)
    (e4r : -2 * a1 + (4 + s) * a2 - 2 * a3 = p * c2 - q * d2)
    (e4i : -2 * b1 + (4 + s) * b2 - 2 * b3 = p * d2 + q * c2)
    (e5r : -2 * a2 + (2 + s) * a3 = p * c3 - q * d3)
    (e5i : -2 * b2 + (2 + s) * b3 = p * d3 + q * c3) :
    a1 = 0 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 0 ∧ a3 = 0 ∧ b3 = 0 := by
  have Kr : s * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2)
      + 2 * ((a1 - a2) ^ 2 + (b1 - b2) ^ 2) + 2 * ((a2 - a3) ^ 2 + (b2 - b3) ^ 2)
      = p * (a1 ^ 2 + b1 ^ 2 + a3 ^ 2 + b3 ^ 2)
        - (p ^ 2 - q ^ 2) * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2) := by
    linear_combination a1 * (e3r - p * e0r + q * e0i) + b1 * (e3i - p * e0i - q * e0r)
      + a2 * (e4r - p * e1r + q * e1i) + b2 * (e4i - p * e1i - q * e1r)
      + a3 * (e5r - p * e2r + q * e2i) + b3 * (e5i - p * e2i - q * e2r)
  have Ki : q * ((a1 ^ 2 + b1 ^ 2 + a3 ^ 2 + b3 ^ 2)
      - 2 * p * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2)) = 0 := by
    linear_combination -(a1 * (e3i - p * e0i - q * e0r)) + b1 * (e3r - p * e0r + q * e0i)
      - a2 * (e4i - p * e1i - q * e1r) + b2 * (e4r - p * e1r + q * e1i)
      - a3 * (e5i - p * e2i - q * e2r) + b3 * (e5r - p * e2r + q * e2i)
  have hN0 : 0 ≤ a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2 := by positivity
  have ha0 : 0 ≤ a1 ^ 2 + b1 ^ 2 + a3 ^ 2 + b3 ^ 2 := by positivity
  have z : ∀ x : ℝ, x ^ 2 ≤ 0 → x = 0 := fun x hx =>
    (pow_eq_zero_iff (two_ne_zero)).mp (le_antisymm hx (sq_nonneg x))
  have fromN : a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2 ≤ 0 →
      a1 = 0 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 0 ∧ a3 = 0 ∧ b3 = 0 := by
    intro h
    refine ⟨z _ ?_, z _ ?_, z _ ?_, z _ ?_, z _ ?_, z _ ?_⟩ <;>
      linarith [sq_nonneg a1, sq_nonneg b1, sq_nonneg a2, sq_nonneg b2, sq_nonneg a3, sq_nonneg b3]
  by_cases hq : q = 0
  · subst hq
    apply fromN
    have h1 : p * (a1 ^ 2 + b1 ^ 2 + a3 ^ 2 + b3 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hp ha0
    have h2 : 0 ≤ s * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2) :=
      mul_nonneg hs hN0
    have h3 : 0 ≤ p ^ 2 * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2) :=
      mul_nonneg (sq_nonneg p) hN0
    have h4 : 0 ≤ 2 * ((a1 - a2) ^ 2 + (b1 - b2) ^ 2) + 2 * ((a2 - a3) ^ 2 + (b2 - b3) ^ 2) := by
      positivity
    rcases hps with hneg | hpos
    · have hp2 : 0 < p ^ 2 := by rw [pow_two]; exact mul_pos_of_neg_of_neg hneg hneg
      have h5 : p ^ 2 * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2) ≤ 0 := by
        linarith
      by_contra hcon
      have := mul_pos hp2 (not_le.mp hcon)
      linarith
    · have h5 : s * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2) ≤ 0 := by
        linarith
      by_contra hcon
      have := mul_pos hpos (not_le.mp hcon)
      linarith
  · have ha : (a1 ^ 2 + b1 ^ 2 + a3 ^ 2 + b3 ^ 2)
        = 2 * p * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2) := by
      rcases mul_eq_zero.mp Ki with h | h
      · exact absurd h hq
      · linarith
    have h1 : p * (a1 ^ 2 + b1 ^ 2 + a2 ^ 2 + b2 ^ 2 + a3 ^ 2 + b3 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hp hN0
    have ha' : a1 ^ 2 + b1 ^ 2 + a3 ^ 2 + b3 ^ 2 ≤ 0 := by linarith
    have ha1 : a1 = 0 := z _ (by linarith [sq_nonneg a1, sq_nonneg b1, sq_nonneg a3, sq_nonneg b3])
    have hb1 : b1 = 0 := z _ (by linarith [sq_nonneg a1, sq_nonneg b1, sq_nonneg a3, sq_nonneg b3])
    have ha3 : a3 = 0 := z _ (by linarith [sq_nonneg a1, sq_nonneg b1, sq_nonneg a3, sq_nonneg b3])
    have hb3 : b3 = 0 := z _ (by linarith [sq_nonneg a1, sq_nonneg b1, sq_nonneg a3, sq_nonneg b3])
    subst ha1 hb1 ha3 hb3
    have hc1 : c1 = 0 := by linarith
    have hd1 : d1 = 0 := by linarith
    subst hc1 hd1
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> linarith

lemma allzero_complex (s : ℝ) (x1 x2 x3 y1 y2 y3 μ : ℂ)
    (hs : 0 ≤ s) (hp : μ.re ≤ 0) (hps : μ.re < 0 ∨ 0 < s)
    (E0 : x1 - y1 = μ * x1) (E1 : -y2 = μ * x2) (E2 : x3 - y3 = μ * x3)
    (E3 : (2 + (s : ℂ)) * x1 - 2 * x2 = μ * y1)
    (E4 : -2 * x1 + (4 + (s : ℂ)) * x2 - 2 * x3 = μ * y2)
    (E5 : -2 * x2 + (2 + (s : ℂ)) * x3 = μ * y3) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 := by
  have e0r := congrArg Complex.re E0
  have e0i := congrArg Complex.im E0
  have e1r := congrArg Complex.re E1
  have e1i := congrArg Complex.im E1
  have e2r := congrArg Complex.re E2
  have e2i := congrArg Complex.im E2
  have e3r := congrArg Complex.re E3
  have e3i := congrArg Complex.im E3
  have e4r := congrArg Complex.re E4
  have e4i := congrArg Complex.im E4
  have e5r := congrArg Complex.re E5
  have e5i := congrArg Complex.im E5
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat] at e0r e0i e1r e1i e2r e2i e3r e3i e4r e4i e5r e5i
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := allzero_real s x1.re x1.im x2.re x2.im x3.re x3.im
    y1.re y1.im y2.re y2.im y3.re y3.im μ.re μ.im hs hp hps
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hx1 : x1 = 0 := Complex.ext h1 h2
  have hx2 : x2 = 0 := Complex.ext h3 h4
  have hx3 : x3 = 0 := Complex.ext h5 h6
  subst hx1 hx2 hx3
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · linear_combination -E0
  · linear_combination -E1
  · linear_combination -E2

theorem OMA.solution : type_of% @OMA.S_mo_323612.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ v hv h
    by_contra hneg'
    have hneg := not_le.mp hneg'
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have e3 := congrFun h 3
    have e4 := congrFun h 4
    have e5 := congrFun h 5
    simp [OMA.S_mo_323612.A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4 e5
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := allzero_complex 0 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) μ
      le_rfl hneg.le (Or.inl hneg)
      (by linear_combination e0) (by linear_combination e1) (by linear_combination e2)
      (by push_cast; linear_combination e3) (by push_cast; linear_combination e4)
      (by push_cast; linear_combination e5)
    apply hv
    funext i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
  · refine ⟨![1, 1, 1, 1, 0, 1], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · funext i
      fin_cases i <;>
        norm_num [OMA.S_mo_323612.A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro μ v hv h
    by_contra hneg'
    have hneg := not_lt.mp hneg'
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have e3 := congrFun h 3
    have e4 := congrFun h 4
    have e5 := congrFun h 5
    simp [OMA.S_mo_323612.A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4 e5
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := allzero_complex 1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) μ
      zero_le_one hneg (Or.inr one_pos)
      (by linear_combination e0) (by linear_combination e1) (by linear_combination e2)
      (by push_cast; linear_combination e3) (by push_cast; linear_combination e4)
      (by push_cast; linear_combination e5)
    apply hv
    funext i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
