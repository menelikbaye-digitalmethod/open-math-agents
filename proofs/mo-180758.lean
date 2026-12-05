import OMAStatements.S_mo_180758
import Mathlib

theorem OMA.mo180758_key1 (p q β : ℝ) (h : ∀ t : ℝ, 0 < t → 0 ≤ p + 2 * β * t + q * t ^ 2) :
    0 ≤ p := by
  by_contra hp
  have hp' : p < 0 := not_le.mp hp
  set K : ℝ := 2 * |β| + |q| + 1 with hK
  have hKpos : 0 < K := by positivity
  set t : ℝ := (-p) / (K + (-p)) with ht
  have hden : 0 < K + (-p) := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := by rw [ht, div_lt_one hden]; linarith
  have htK : t * K < -p := by
    rw [ht, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  have h1 : β * t ≤ |β| * t := mul_le_mul_of_nonneg_right (le_abs_self β) ht0.le
  have h2 : q * t ^ 2 ≤ |q| * t := by
    have h3 : q * t ^ 2 ≤ |q| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self q) (sq_nonneg t)
    have h4 : |q| * t ^ 2 ≤ |q| * t := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg q)
      nlinarith
    linarith
  have h5 := h t ht0
  have h6 : t * K = 2 * |β| * t + |q| * t + t := by rw [hK]; ring
  nlinarith

theorem OMA.mo180758_real (a c m1 m2 : ℝ)
    (H : ∀ p q : ℝ, 0 ≤ a * (p ^ 2 + q ^ 2) + c * ((p ^ 2 - q ^ 2) ^ 2 + (2 * p * q) ^ 2)
      + 2 * ((p * (p ^ 2 - q ^ 2) + q * (2 * p * q)) * m1
        - (p * (2 * p * q) - q * (p ^ 2 - q ^ 2)) * m2)) :
    ∀ u1 u2 w1 w2 : ℝ, 0 ≤ a * (u1 ^ 2 + u2 ^ 2) + c * (w1 ^ 2 + w2 ^ 2)
      + 2 * ((u1 * w1 + u2 * w2) * m1 - (u1 * w2 - u2 * w1) * m2) := by
  have G : ∀ p q : ℝ, 0 < p ^ 2 + q ^ 2 →
      0 ≤ a + 2 * (p * m1 - q * m2) + c * (p ^ 2 + q ^ 2) := by
    intro p q hN
    have h := H p q
    have e : a * (p ^ 2 + q ^ 2) + c * ((p ^ 2 - q ^ 2) ^ 2 + (2 * p * q) ^ 2)
      + 2 * ((p * (p ^ 2 - q ^ 2) + q * (2 * p * q)) * m1
        - (p * (2 * p * q) - q * (p ^ 2 - q ^ 2)) * m2)
        = (p ^ 2 + q ^ 2) * (a + 2 * (p * m1 - q * m2) + c * (p ^ 2 + q ^ 2)) := by ring
    rw [e] at h
    exact (mul_nonneg_iff_of_pos_left hN).mp h
  have ha : 0 ≤ a := by
    apply OMA.mo180758_key1 a c m1
    intro t ht
    have := G t 0 (by positivity)
    linarith
  have hc : 0 ≤ c := by
    apply OMA.mo180758_key1 c a m1
    intro s hs
    have h := G (1 / s) 0 (by positivity)
    have e : c + 2 * m1 * s + a * s ^ 2
        = s ^ 2 * (a + 2 * (1 / s * m1 - 0 * m2) + c * ((1 / s) ^ 2 + 0 ^ 2)) := by
      field_simp
      ring
    rw [e]
    exact mul_nonneg (sq_nonneg s) h
  intro u1 u2 w1 w2
  by_cases hu : u1 ^ 2 + u2 ^ 2 = 0
  · have h1 : u1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
    have h2 : u2 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
    subst h1 h2
    have : 0 ≤ c * (w1 ^ 2 + w2 ^ 2) := mul_nonneg hc (by positivity)
    simpa using this
  · have hN : 0 < u1 ^ 2 + u2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hu)
    by_cases hw : w1 ^ 2 + w2 ^ 2 = 0
    · have h1 : w1 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
      have h2 : w2 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
      subst h1 h2
      have : 0 ≤ a * (u1 ^ 2 + u2 ^ 2) := mul_nonneg ha hN.le
      simpa using this
    · have hW : 0 < w1 ^ 2 + w2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hw)
      set N : ℝ := u1 ^ 2 + u2 ^ 2 with hNdef
      have hpq : ((u1 * w1 + u2 * w2) / N) ^ 2 + ((u1 * w2 - u2 * w1) / N) ^ 2
          = (w1 ^ 2 + w2 ^ 2) / N := by
        field_simp
        rw [hNdef]
        ring
      have h := G ((u1 * w1 + u2 * w2) / N) ((u1 * w2 - u2 * w1) / N)
        (by rw [hpq]; exact div_pos hW hN)
      rw [hpq] at h
      have e : a * N + c * (w1 ^ 2 + w2 ^ 2)
          + 2 * ((u1 * w1 + u2 * w2) * m1 - (u1 * w2 - u2 * w1) * m2)
          = N * (a + 2 * ((u1 * w1 + u2 * w2) / N * m1 - (u1 * w2 - u2 * w1) / N * m2)
            + c * ((w1 ^ 2 + w2 ^ 2) / N)) := by
        field_simp
        ring
      rw [e]
      exact mul_nonneg hN.le h

open OMA.S_mo_180758 in
theorem OMA.solution : type_of% @OMA.S_mo_180758.main := by
  refine ⟨?_, ?_⟩
  · intro M hM
    refine ⟨?_, fun h z => h _⟩
    intro H x
    have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
    have formula : ∀ x : Fin 2 → ℂ, Form M x
        = (M 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) + (M 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2)
          + 2 * (((x 0).re * (x 1).re + (x 0).im * (x 1).im) * (M 0 1).re
            - ((x 0).re * (x 1).im - (x 0).im * (x 1).re) * (M 0 1).im) := by
      intro x
      simp only [Form, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, Pi.star_apply,
        Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.add_im]
      ring
    rw [formula]
    apply OMA.mo180758_real (M 0 0).re (M 1 1).re (M 0 1).re (M 0 1).im
    intro p q
    have h := H ⟨p, q⟩
    rw [formula] at h
    have e2 : ∀ w : ℂ, w ^ (1 + 1) = w * w := fun w => by ring
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, e2, Complex.mul_re, Complex.mul_im,
      pow_two] at h
    simp only [pow_two]
    convert h using 1
    ring
  · refine ⟨!![0, 0, -1; 0, 2, 0; -1, 0, 0], ?_, ?_, ?_⟩
    · apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro z
      simp only [Form, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.star_apply,
        Complex.star_def]
      simp [pow_succ, Complex.mul_re, Complex.mul_im]
      nlinarith [mul_nonneg (sq_nonneg z.im) (sq_nonneg z.re),
        mul_nonneg (sq_nonneg z.im) (sq_nonneg z.im)]
    · intro h
      have h1 := h ![1, 0, 1]
      simp [Form, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
      linarith
