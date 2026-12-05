import OMAStatements.S_mo_358029
import Mathlib

open OMA.S_mo_358029

theorem OMA.key (g : ℝ → ℂ) (hg : Function.Periodic g (2 * Real.pi)) (a b : ℂ)
    (ha : Complex.exp (a * ((2 * Real.pi : ℝ) : ℂ)) = 1)
    (hb : Complex.exp (b * ((2 * Real.pi : ℝ) : ℂ)) = 1) (hab : a + b ≠ 0) :
    (∫ t in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..2 * Real.pi,
      g (t - s) * (Complex.exp (a * s) * Complex.exp (b * t))) = 0 := by
  have hP : Function.Periodic (fun u : ℝ => g u * Complex.exp (-(a * u))) (2 * Real.pi) := by
    intro u
    simp only
    rw [hg u]
    congr 1
    have : -(a * ((u + 2 * Real.pi : ℝ) : ℂ)) = -(a * u) + -(a * ((2 * Real.pi : ℝ) : ℂ)) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_neg (a * ((2 * Real.pi : ℝ) : ℂ)), ha]
    simp
  have inner : ∀ t : ℝ, (∫ s in (0 : ℝ)..2 * Real.pi,
      g (t - s) * (Complex.exp (a * s) * Complex.exp (b * t)))
      = Complex.exp ((a + b) * t) *
        ∫ u in (0 : ℝ)..2 * Real.pi, g u * Complex.exp (-(a * u)) := by
    intro t
    have h1 : (∫ s in (0 : ℝ)..2 * Real.pi,
        g (t - s) * (Complex.exp (a * s) * Complex.exp (b * t)))
        = ∫ s in (0 : ℝ)..2 * Real.pi,
          (fun u : ℝ => Complex.exp ((a + b) * t) * (g u * Complex.exp (-(a * u)))) (t - s) := by
      congr 1
      funext s
      simp only
      rw [← Complex.exp_add, mul_left_comm (Complex.exp ((a + b) * t)), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h1, intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => Complex.exp ((a + b) * t) * (g u * Complex.exp (-(a * u)))) t,
      intervalIntegral.integral_const_mul]
    congr 1
    have h2 := hP.intervalIntegral_add_eq (t - 2 * Real.pi) 0
    simpa only [sub_zero, zero_add, sub_add_cancel] using h2
  simp_rw [inner]
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hab]
  have h3 : Complex.exp ((a + b) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [add_mul, Complex.exp_add, ha, hb, one_mul]
  rw [h3]
  simp

theorem OMA.G_eq (t s : ℝ) : G t s =
    -(1 / (2 * Real.pi)) * (2 * (Real.log ∘ fun x : ℝ => 2 * Real.sin ((t - x) / 2)) s - 1) := by
  unfold G
  have : 4 * Real.sin ((t - s) / 2) ^ 2 = (2 * Real.sin ((t - s) / 2)) ^ 2 := by ring
  rw [this, Real.log_pow]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_358029.main := by
  have hper : Function.Periodic (fun u : ℝ => ((-(1 / (2 * Real.pi)) *
      (Real.log (4 * Real.sin (u / 2) ^ 2) - 1) : ℝ) : ℂ)) (2 * Real.pi) := by
    intro u
    simp only
    have : Real.sin ((u + 2 * Real.pi) / 2) = -Real.sin (u / 2) := by
      rw [show (u + 2 * Real.pi) / 2 = u / 2 + Real.pi by ring, Real.sin_add_pi]
    rw [this, neg_sq]
  have hI : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have := Complex.exp_nat_mul_two_pi_mul_I 1
    rw [← this]; congr 1; push_cast; ring
  have h2I : Complex.exp (2 * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have := Complex.exp_nat_mul_two_pi_mul_I 2
    rw [← this]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have han : AnalyticOnNhd ℝ (fun x : ℝ => 2 * Real.sin ((t - x) / 2)) Set.univ := by
      intro x _
      fun_prop
    have hmero : MeromorphicOn (fun x : ℝ => 2 * Real.sin ((t - x) / 2))
        (Set.uIcc 0 (2 * Real.pi)) := fun x _ => (han x trivial).meromorphicAt
    have h1 := hmero.intervalIntegrable_log
    have h2 := ((h1.const_mul 2).sub (intervalIntegrable_const (c := (1 : ℝ)))).const_mul
      (-(1 / (2 * Real.pi)))
    refine h2.congr ?_
    intro s _
    simp only
    rw [OMA.G_eq]
  · exact OMA.key _ hper Complex.I Complex.I hI hI (by simp)
  · refine OMA.key _ hper (2 * Complex.I) Complex.I h2I hI ?_
    intro h
    have : (3 : ℂ) * Complex.I = 0 := by rw [← h]; ring
    simp at this
