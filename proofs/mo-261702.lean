import OMAStatements.S_mo_261702
import Mathlib
open Set Polynomial Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261702.main) := by
  intro h
  obtain ⟨r,p,hr,h0,hp⟩ := h 1
  let a := r / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have har : a < r := by dsimp [a]; linarith
  have he (x : ℝ) : (p a).eval x = Real.exp (a*x) := by
    let f := fun t : ℝ => (p t).eval x * Real.exp (-(t*x))
    have hd (t : ℝ) (ht : t ∈ Ioo (-r) r) : HasDerivAt f 0 t := by
      apply ((hp t ht x).mul (((hasDerivAt_id t).mul_const x).neg.exp)).congr_deriv
      simp only [id_eq,one_mul,smul_eq_mul]
      ring
    have sub : Icc 0 a ⊆ Ioo (-r) r := by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have eq := constant_of_derivWithin_zero (f := f) (fun t ht => (hd t (sub ht)).differentiableAt.differentiableWithinAt) (fun t ht => (hd t (sub ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha t ⟨ht.1, ht.2.le⟩)) a ⟨ha.le,le_rfl⟩
    simp [f,h0,Real.exp_neg] at eq
    field_simp at eq
    linarith
  have allD : ∀ n : ℕ, ∀ x : ℝ, ((derivative^[n]) (p a)).eval x = a^n * Real.exp (a*x) := by
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih =>
      intro x
      have d := (((derivative^[n]) (p a)).hasDerivAt x)
      rw [funext ih] at d
      have e := ((((hasDerivAt_id x).const_mul a).exp).const_mul (a^n))
      simpa [Function.iterate_succ_apply',pow_succ,mul_assoc,mul_left_comm,mul_comm] using d.unique e
  have z := allD ((p a).natDegree+1) 0
  rw [iterate_derivative_eq_zero (by omega : (p a).natDegree < (p a).natDegree+1), eval_zero] at z
  have : (0:ℝ) < a ^ ((p a).natDegree+1) * Real.exp (a*0) := by positivity
  linarith
