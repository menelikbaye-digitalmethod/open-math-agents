import OMAStatements.S_mo_450692
import Mathlib

open scoped Matrix.Norms.Operator
open NormedSpace

lemma OMA.hasDerivAt_E (x : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • x)) (exp (t • x) * x) t := by
  convert (hasDerivAt_exp_smul_const (𝕂 := ℝ) x t) using 1
  all_goals rfl

lemma OMA.mul450 {c d : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {c' d' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s => c s * d s) (c' * d t + c t * d') t := by
  convert hc.mul hd using 1
  all_goals try rfl

lemma OMA.exp450_mul (z : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) :
    exp (a • z) * exp (b • z) = exp ((a + b) • z) := by
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl z).smul_left a).smul_right b

lemma OMA.entry450 {N : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {N' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h : HasDerivAt N N' t) (i j : Fin 2) :
    HasDerivAt (fun s => N s i j) (N' i j) t := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h

lemma OMA.det_exp450 (w : Matrix (Fin 2) (Fin 2) ℂ) (hw : w.trace = 0) : (exp w).det = 1 := by
  have hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (exp (s • w)).det) 0 t := by
    intro t
    have hN := OMA.hasDerivAt_E w t
    have h00 := OMA.entry450 hN 0 0
    have h01 := OMA.entry450 hN 0 1
    have h10 := OMA.entry450 hN 1 0
    have h11 := OMA.entry450 hN 1 1
    have key := (h00.mul h11).sub (h01.mul h10)
    have hfe : (fun s : ℝ => (exp (s • w)).det) = fun s =>
        exp (s • w) 0 0 * exp (s • w) 1 1 - exp (s • w) 0 1 * exp (s • w) 1 0 := by
      funext s; rw [Matrix.det_fin_two]
    rw [hfe]
    convert key using 1
    all_goals try rfl
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.trace_fin_two] at hw
    linear_combination (-(exp (t • w) 0 0 * exp (t • w) 1 1 - exp (t • w) 0 1 * exp (t • w) 1 0)) * hw
  have hconst := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv)
  have h1 := hconst 1 0
  simp only [one_smul, zero_smul, exp_zero, Matrix.det_one] at h1
  exact h1

lemma OMA.hom_exp450 (c : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : c 0 = 1) (hmul : ∀ s t, c (s + t) = c s * c t) (hd : HasDerivAt c A 0) :
    ∀ t, c t = exp (t • A) := by
  have hdt : ∀ t, HasDerivAt c (c t * A) t := by
    intro t
    have h1 : HasDerivAt (fun h => c t * c h) (c t * A) 0 := by
      have := OMA.mul450 (hasDerivAt_const (0:ℝ) (c t)) hd
      convert this using 1
      simp
    have h2 : HasDerivAt (fun h => c t * c h) (c t * A) (t - t) := by rwa [sub_self]
    have h3 := h2.comp_sub_const t t
    have h4 : (fun x => c t * c (x - t)) = c := by
      funext x; rw [← hmul, add_sub_cancel]
    rwa [h4] at h3
  have hg : ∀ t, HasDerivAt (fun s => c s * exp (s • (-A))) 0 t := by
    intro t
    have h5 := OMA.mul450 (hdt t) (OMA.hasDerivAt_E (-A) t)
    have hc : Commute A (exp (t • (-A))) := ((Commute.refl A).neg_right.smul_right t).exp_right
    convert h5 using 1
    rw [mul_assoc, hc.eq, mul_neg, mul_neg, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv)
  intro t
  have h1 := hconst t 0
  simp only [zero_smul, exp_zero, mul_one, h0] at h1
  have h2 : exp (t • (-A)) * exp (t • A) = 1 := by
    rw [smul_neg, ← neg_smul, OMA.exp450_mul, neg_add_cancel, zero_smul, exp_zero]
  calc c t = c t * (exp (t • (-A)) * exp (t • A)) := by rw [h2, mul_one]
    _ = exp (t • A) := by rw [← mul_assoc, h1, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_450692.main := by
  intro x y hx hy
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hE : ∀ t, OMA.S_mo_450692.E x t = exp (t • x) := fun t => rfl
  constructor
  · rintro ⟨b, hb0, -, hbd, hco, rfl⟩
    have hc := OMA.hom_exp450 (fun t => b t * exp (t • x)) (y + x)
      (by simp [hb0])
      (by
        intro s t
        show b (s + t) * exp ((s + t) • x) = b s * exp (s • x) * (b t * exp (t • x))
        rw [hco s t]
        simp only [hE]
        rw [mul_assoc (b s * exp (s • x) * b t), OMA.exp450_mul,
          show -s + (s + t) = t by ring, mul_assoc (b s * exp (s • x))])
      (by
        have := OMA.mul450 hbd (OMA.hasDerivAt_E x 0)
        convert this using 1
        simp [hb0])
    have h1 := hc 1
    simp only [one_smul] at h1
    have h2 : exp x * exp (-x) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
    calc b 1 = b 1 * (exp x * exp (-x)) := by rw [h2, mul_one]
      _ = exp (x + y) * exp (-x) := by rw [← mul_assoc, h1, add_comm]
  · rintro rfl
    refine ⟨fun t => exp (t • (x + y)) * exp (t • (-x)), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [zero_smul, exp_zero, mul_one]
    · intro t
      simp only [Matrix.det_mul]
      rw [OMA.det_exp450, OMA.det_exp450, mul_one]
      · rw [Matrix.trace_smul, Matrix.trace_neg, hx, neg_zero, smul_zero]
      · rw [Matrix.trace_smul, Matrix.trace_add, hx, hy, add_zero, smul_zero]
    · convert OMA.mul450 (OMA.hasDerivAt_E (x + y) 0) (OMA.hasDerivAt_E (-x) 0) using 1
      simp only [zero_smul, exp_zero, one_mul, mul_one]
      abel
    · intro s t
      simp only [hE, smul_neg, ← neg_smul]
      rw [mul_assoc (exp (s • (x + y))), OMA.exp450_mul x (-s) s, neg_add_cancel, zero_smul,
        exp_zero, mul_one, ← mul_assoc, OMA.exp450_mul (x + y) s t, mul_assoc,
        OMA.exp450_mul x (-t) (-s), show -t + -s = -(s + t) by ring]
    · simp only [one_smul]
