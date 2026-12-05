import OMAStatements.S_mo_236354
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Disproof of `OMA.S_mo_236354.main` (MathOverflow 236354 — 1D inhomogeneous linear Schrödinger
equation).

Take `L = 1`, `T = 1`, and for each integer `n ≥ 1`, set `k_n = n π` and `ω_n = k_n²`.
Consider the resonant forcing and exact solution
  `f_n(x, t) = exp(i ω_n t) * sin(k_n x)`,
  `u_n(x, t) = -i t * exp(i ω_n t) * sin(k_n x)`.
Then:
1. Both `u_n` and `f_n` are `C^∞` on `ℝ × ℝ`, satisfy `u_n(0, t) = u_n(1, t) = 0` and
   `u_n(x, 0) = 0`, and solve `i ∂_t u_n - ∂_xx u_n = f_n` everywhere.
2. `∫_0^1 ∫_0^1 ‖f_n(x, t)‖² dx dt = 1 / 2` (independent of `n`).
3. `∂_x u_n(x, t) = -i t * exp(i ω_n t) * k_n cos(k_n x)`, so
   `∫_0^1 ∫_0^1 ‖∂_x u_n(x, t)‖² dx dt = (n π)² / 6`.
4. Thus `‖(u_n)_x‖_{L²} / ‖f_n‖_{L²} = n π / √3 → ∞` as `n → ∞`, so no constant `C` can satisfy
   `‖u_x‖_{L²} ≤ C ‖f‖_{L²}` for all smooth solutions.
-/

namespace OMA.P_mo_236354

open OMA.S_mo_236354
open scoped ContDiff

private noncomputable def kn (n : ℕ) : ℝ := (n : ℝ) * Real.pi
private noncomputable def wn (n : ℕ) : ℝ := (kn n) ^ 2

private noncomputable def fn (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (wn n : ℂ) * (p.2 : ℂ)) * (Real.sin (kn n * p.1) : ℂ)

private noncomputable def un (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  (-Complex.I * (p.2 : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (p.2 : ℂ))) *
    (Real.sin (kn n * p.1) : ℂ)

private lemma contDiff_ofReal_comp {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (g p : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hg

private lemma contDiff_fn (n : ℕ) : ContDiff ℝ ∞ (fn n) := by
  unfold fn
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * (wn n : ℂ) * (p.2 : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (contDiff_ofReal_comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (Real.sin (kn n * p.1) : ℂ)) :=
    contDiff_ofReal_comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  exact h1.mul h2

private lemma contDiff_un (n : ℕ) : ContDiff ℝ ∞ (un n) := by
  unfold un
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      -Complex.I * (p.2 : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (p.2 : ℂ))) :=
    (contDiff_const.mul (contDiff_ofReal_comp contDiff_snd)).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_ofReal_comp contDiff_snd)))
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (Real.sin (kn n * p.1) : ℂ)) :=
    contDiff_ofReal_comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  exact h1.mul h2

private lemma hasDerivAt_exp_iwt (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (wn n : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ)) * (Complex.I * (wn n : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ => Complex.I * (wn n : ℂ) * (s : ℂ))
      (Complex.I * (wn n : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa using h1.const_mul (Complex.I * (wn n : ℂ))
  exact hlin.cexp

private lemma ut_un (n : ℕ) (x t : ℝ) :
    ut (un n) x t =
      ((-Complex.I + (wn n : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ))) *
        (Real.sin (kn n * x) : ℂ) := by
  unfold ut un
  dsimp only
  have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ)) (-Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
  have hprod := hlin.mul (hasDerivAt_exp_iwt n t)
  have hfull := hprod.mul_const (Real.sin (kn n * x) : ℂ)
  have hfull' : HasDerivAt
      (fun s : ℝ => -Complex.I * (s : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (s : ℂ)) *
        (Real.sin (kn n * x) : ℂ))
      ((-Complex.I * Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ)) +
          -Complex.I * (t : ℂ) * (Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ)) *
            (Complex.I * (wn n : ℂ)))) * (Real.sin (kn n * x) : ℂ)) t := hfull
  rw [hfull'.deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma ux_un (n : ℕ) (x t : ℝ) :
    ux (un n) x t =
      (-Complex.I * (t : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ))) *
        ((kn n * Real.cos (kn n * x) : ℝ) : ℂ) := by
  unfold ux un
  dsimp only
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (kn n * y)) (Real.cos (kn n * x) * kn n) x := by
    have hmul : HasDerivAt (fun y : ℝ => kn n * y) (kn n) x := by
      simpa using (hasDerivAt_id x).const_mul (kn n)
    exact Real.hasDerivAt_sin (kn n * x) |>.comp x hmul
  have hsinC : HasDerivAt (fun y : ℝ => (Real.sin (kn n * y) : ℂ))
      ((Real.cos (kn n * x) * kn n : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hsin
  have hfull := hsinC.const_mul
    (-Complex.I * (t : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ)))
  rw [hfull.deriv]
  push_cast
  ring

private lemma uxx_un (n : ℕ) (x t : ℝ) :
    uxx (un n) x t =
      (-Complex.I * (t : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ))) *
        (-(wn n : ℂ) * (Real.sin (kn n * x) : ℂ)) := by
  unfold uxx
  have heq : (fun y : ℝ => ux (un n) y t) =
      (fun y : ℝ => (-Complex.I * (t : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ))) *
        ((kn n * Real.cos (kn n * y) : ℝ) : ℂ)) := by
    funext y
    exact ux_un n y t
  rw [heq]
  have hcos : HasDerivAt (fun y : ℝ => kn n * Real.cos (kn n * y))
      (kn n * (-Real.sin (kn n * x) * kn n)) x := by
    have hmul : HasDerivAt (fun y : ℝ => kn n * y) (kn n) x := by
      simpa using (hasDerivAt_id x).const_mul (kn n)
    exact ((Real.hasDerivAt_cos (kn n * x)).comp x hmul).const_mul (kn n)
  have hcosC : HasDerivAt (fun y : ℝ => ((kn n * Real.cos (kn n * y) : ℝ) : ℂ))
      ((kn n * (-Real.sin (kn n * x) * kn n) : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hcos
  have hfull := hcosC.const_mul
    (-Complex.I * (t : ℂ) * Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ)))
  rw [hfull.deriv]
  unfold wn
  push_cast
  ring

private lemma pde_un (n : ℕ) (x t : ℝ) :
    Complex.I * ut (un n) x t - uxx (un n) x t = fn n (x, t) := by
  rw [ut_un, uxx_un]
  unfold fn
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma norm_exp_iwt (n : ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (wn n : ℂ) * (t : ℂ))‖ = 1 := by
  have : Complex.I * (wn n : ℂ) * (t : ℂ) = ((wn n * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma integral_cos_two_n_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * kn n * x) = 0 := by
  have hc : 2 * kn n ≠ 0 := by
    unfold kn
    exact mul_ne_zero two_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_ne_zero)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Real.sin (2 * kn n * y) / (2 * kn n))
        (Real.cos (2 * kn n * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => Real.sin (2 * kn n * y))
        (Real.cos (2 * kn n * x) * (2 * kn n)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 2 * kn n * y) (2 * kn n) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * kn n)
      exact (Real.hasDerivAt_sin (2 * kn n * x)).comp x hlin
    have hdiv := h1.div_const (2 * kn n)
    rwa [mul_div_cancel_right₀ (Real.cos (2 * kn n * x)) hc] at hdiv
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos (2 * kn n * x))
      MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hsin1 : Real.sin (2 * kn n * 1) = 0 := by
    unfold kn
    have : 2 * ((n : ℝ) * Real.pi) * 1 = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  rw [hsin1]
  simp

private lemma integral_sin_sq {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.sin (kn n * x) ^ 2 = 1 / 2 := by
  have heq : (fun x : ℝ => Real.sin (kn n * x) ^ 2) =
      (fun x : ℝ => (1 : ℝ) / 2 - (1 / 2) * Real.cos (2 * kn n * x)) := by
    funext x
    have h := Real.cos_two_mul (kn n * x)
    have h2 := Real.sin_sq_add_cos_sq (kn n * x)
    have : 2 * (kn n * x) = 2 * kn n * x := by ring
    rw [this] at h
    linarith
  have hi2 : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * Real.cos (2 * kn n * x))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_sub intervalIntegrable_const hi2]
  rw [intervalIntegral.integral_const_mul, integral_cos_two_n_pi hn]
  simp

private lemma integral_cos_sq {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (kn n * x) ^ 2 = 1 / 2 := by
  have heq : (fun x : ℝ => Real.cos (kn n * x) ^ 2) =
      (fun x : ℝ => (1 : ℝ) / 2 + (1 / 2) * Real.cos (2 * kn n * x)) := by
    funext x
    have h := Real.cos_two_mul (kn n * x)
    have h2 := Real.sin_sq_add_cos_sq (kn n * x)
    have : 2 * (kn n * x) = 2 * kn n * x := by ring
    rw [this] at h
    linarith
  have hi2 : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * Real.cos (2 * kn n * x))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const hi2]
  rw [intervalIntegral.integral_const_mul, integral_cos_two_n_pi hn]
  simp

private lemma spaceTimeL2_fn {n : ℕ} (hn : n ≠ 0) :
    spaceTimeL2 1 1 (fn n) = Real.sqrt (1 / 2) := by
  unfold spaceTimeL2
  congr 1
  have hinner : ∀ t : ℝ, (∫ x in (0 : ℝ)..1, ‖fn n (x, t)‖ ^ 2) = 1 / 2 := by
    intro t
    have hpt : (fun x : ℝ => ‖fn n (x, t)‖ ^ 2) = (fun x : ℝ => Real.sin (kn n * x) ^ 2) := by
      funext x
      unfold fn
      rw [norm_mul, norm_exp_iwt, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hpt, integral_sin_sq hn]
  simp_rw [hinner]
  simp

private lemma spaceTimeL2_ux_un {n : ℕ} (hn : n ≠ 0) :
    spaceTimeL2 1 1 (fun p => ux (un n) p.1 p.2) = Real.sqrt ((kn n) ^ 2 / 6) := by
  unfold spaceTimeL2
  congr 1
  have hinner : ∀ t : ℝ, (∫ x in (0 : ℝ)..1, ‖ux (un n) x t‖ ^ 2) =
      (t ^ 2 * (kn n) ^ 2) * (1 / 2) := by
    intro t
    have hpt : (fun x : ℝ => ‖ux (un n) x t‖ ^ 2) =
        (fun x : ℝ => (t ^ 2 * (kn n) ^ 2) * Real.cos (kn n * x) ^ 2) := by
      funext x
      rw [ux_un]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_exp_iwt, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
      ring
    rw [hpt, intervalIntegral.integral_const_mul, integral_cos_sq hn]
  simp_rw [hinner]
  have hpull : (fun t : ℝ => t ^ 2 * (kn n) ^ 2 * (1 / 2)) =
      (fun t : ℝ => ((kn n) ^ 2 / 2) * t ^ 2) := by
    funext t
    ring
  rw [hpull, intervalIntegral.integral_const_mul]
  have ht2 : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  rw [ht2]
  ring

end OMA.P_mo_236354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236354.main) := by
  open OMA.S_mo_236354 OMA.P_mo_236354 in
  intro hmain
  rcases hmain 1 1 zero_lt_one zero_lt_one with ⟨C, hC⟩
  have hbound : ∀ n : ℕ, n ≠ 0 →
      Real.sqrt ((kn n) ^ 2 / 6) ≤ C * Real.sqrt (1 / 2) := by
    intro n hn
    have hspec := hC (un n) (fn n) (contDiff_un n) (contDiff_fn n)
      (fun x _ t _ => pde_un n x t)
      (fun t _ => by
        refine ⟨?_, ?_⟩
        · simp [un]
        · simp [un, kn, Real.sin_nat_mul_pi])
      (fun x _ => by simp [un])
    rwa [spaceTimeL2_ux_un hn, spaceTimeL2_fn hn] at hspec
  -- Choose `n ≥ 1` with `n > |C| + 1`.
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (|C| + 1)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0] at hn_gt
    simp at hn_gt
    linarith [abs_nonneg C]
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
  have h := hbound n hn_ne
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hn_real : |C| + 1 < (n : ℝ) := hn_gt
  have hkn_gt : 2 * (|C| + 1) < kn n := by
    unfold kn
    nlinarith [abs_nonneg C]
  have hC_nonneg : 0 ≤ C := by
    by_contra hlt
    push Not at hlt
    have hsqrt_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hLHS : 0 ≤ Real.sqrt ((kn n) ^ 2 / 6) := Real.sqrt_nonneg _
    nlinarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h
  rw [Real.mul_self_sqrt (by positivity)] at hsq
  have hRHS_sq : (C * Real.sqrt (1 / 2)) * (C * Real.sqrt (1 / 2)) = C ^ 2 / 2 := by
    have : (C * Real.sqrt (1 / 2)) * (C * Real.sqrt (1 / 2)) =
        C ^ 2 * (Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) := by ring
    rw [this, Real.mul_self_sqrt (by norm_num)]
    ring
  rw [hRHS_sq] at hsq
  have hC_eq : |C| = C := abs_of_nonneg hC_nonneg
  rw [hC_eq] at hkn_gt
  nlinarith
