import OMAStatements.S_mo_442830
import Mathlib

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro h
  have key : ∀ s : ℝ, starRingEnd ℂ (cexp (-I * (s:ℂ)^2/2)) * cexp (-I * (s:ℂ)^2/2) = 1 := by
    intro s
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) (-I * (s:ℂ)^2/2) + (-I * (s:ℂ)^2/2) = 0 := by
      simp [map_div₀, Complex.conj_ofReal, map_ofNat]
      ring
    rw [this, Complex.exp_zero]
  have hd : ∀ r : ℝ, HasDerivAt (fun s : ℝ => cexp (-I * (s:ℂ)^2/2))
      (-I * ((r:ℂ) * cexp (-I * (r:ℂ)^2/2))) r := by
    intro r
    have h1 : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
    refine (((h1.pow 2).const_mul (-I) |>.div_const 2).cexp).congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [show (2:ℕ)-1 = 1 from rfl]
    ring
  obtain ⟨_, h2⟩ := h 1 Set.univ (fun r => Matrix.of fun _ _ => (r:ℂ))
    (fun s => Matrix.of fun _ _ => cexp (-I * (s:ℂ)^2/2)) trivial
    (by
      intro r
      ext i j
      simp [Matrix.conjTranspose_apply])
    (by
      intro t _
      constructor
      · ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply]
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simpa using key t
      · ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply]
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        rw [mul_comm]
        simpa using key t)
    (by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp)
    (by
      intro t _ r _ i j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
      exact (hd r).hasDerivWithinAt)
  have e := congrFun (congrFun (h2 1 trivial 1 trivial trivial) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply] at e
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨n, hn⟩ := e
  have him := congrArg Complex.im hn
  push_cast at him
  simp at him
  have h4 : ((1 + 1 : ℂ) ^ 2).re = 4 := by norm_num
  rw [h4] at him
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith
  · subst hn0
    norm_num at him
  · have : (1:ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
