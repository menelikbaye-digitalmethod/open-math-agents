import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2.H1
-- Credit: @theopavlove

/-!
Absolute summability at 2 gives a stretched-exponential estimate at infinity for
this Bessel theta series. The scaled inversion then transfers the estimate to zero;
the factor x⁻² is absorbed into half the exponential decay.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R1

open MeasureTheory Asymptotics Filter Set
open scoped Topology

-- The local Euler-factor input is absolute Dirichlet summability at s = 2.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    Summable (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (n : ℝ)^2)

-- The global input is the weight-two inversion of the quadratic theta series.
-- Its conductor-dependent scale D corresponds to the completion D^(-s/2) Γ(s)^2 L(s).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ => ∫ y : ℝ, Real.exp (-(t * Real.exp (-y) + Real.exp y))
    let θ := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (D : ℝ) (ε : ℂ), 0 < D ∧ ∀ x : ℝ, 0 < x →
      θ x = ε * ((D / x^2 : ℝ) : ℂ) * θ (D / x)

lemma fourth_mul_exp_le {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    z^4 * Real.exp (-(b * z)) ≤ (4 / b)^4 := by
  have hy : 0 ≤ b * z / 4 := by positivity
  have hle : b * z / 4 ≤ Real.exp (b * z / 4) := by
    linarith [Real.add_one_le_exp (b * z / 4)]
  have hp : (b / 4)^4 * z^4 ≤ Real.exp (b * z) := by
    calc
      _ = (b * z / 4)^4 := by ring
      _ ≤ Real.exp (b * z / 4)^4 := pow_le_pow_left₀ hy hle 4
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc : (4 / b)^4 * (b / 4)^4 = 1 := by
    rw [← mul_pow, show 4 / b * (b / 4) = 1 by field_simp, one_pow]
  apply le_of_mul_le_mul_right _ (show 0 < (b / 4)^4 by positivity)
  rw [hc]
  calc
    _ = ((b / 4)^4 * z^4) * Real.exp (-(b * z)) := by ring
    _ ≤ Real.exp (b * z) * Real.exp (-(b * z)) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma kernel_bound (t : ℝ) (ht : 1 ≤ t) :
    ‖∫ y : ℝ, Real.exp (-(t * Real.exp (-y) + Real.exp y))‖ ≤
      (∫ y : ℝ, Real.exp (-(1 / 8 : ℝ) * y^2)) * Real.exp (-Real.sqrt t) := by
  let f := fun y : ℝ => Real.exp (-(t * Real.exp (-y) + Real.exp y))
  let g := fun y : ℝ => Real.exp (-(1 / 8 : ℝ) * y^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 8 : ℝ))
  have hmajor (y : ℝ) : f y ≤ Real.exp (-Real.sqrt t) * g y := by
    have ht0 : 0 ≤ t := by linarith
    have hpos : 0 ≤ t * Real.exp (-y) := mul_nonneg ht0 (Real.exp_pos _).le
    have ham : 2 * Real.sqrt t ≤ t * Real.exp (-y) + Real.exp y := by
      apply two_mul_le_add_of_sq_le_mul hpos (Real.exp_pos y).le
      rw [Real.sq_sqrt ht0, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have habs : Real.exp |y| ≤ t * Real.exp (-y) + Real.exp y := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
        linarith
      · rw [abs_of_nonpos hy]
        calc
          Real.exp (-y) = 1 * Real.exp (-y) := (one_mul _).symm
          _ ≤ t * Real.exp (-y) := mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
          _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le
    have hsq : y^2 / 4 ≤ Real.exp |y| := by
      have hn : 0 ≤ |y| / 2 := by positivity
      have hle : |y| / 2 ≤ Real.exp (|y| / 2) := by
        linarith [Real.add_one_le_exp (|y| / 2)]
      calc
        _ = (|y| / 2)^2 := by rw [div_pow, sq_abs]; ring
        _ ≤ Real.exp (|y| / 2)^2 := pow_le_pow_left₀ hn hle 2
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    dsimp only [f, g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hsq.trans habs]
  have hgp : Integrable (fun y => Real.exp (-Real.sqrt t) * g y) := hg.const_mul _
  have hfn : ∀ y, 0 ≤ f y := fun y => (Real.exp_pos _).le
  have hf : Integrable f := hgp.mono' (by dsimp [f]; fun_prop) (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn y)]
    exact hmajor y)
  change ‖∫ y, f y‖ ≤ (∫ y, g y) * Real.exp (-Real.sqrt t)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hfn), mul_comm, ← integral_const_mul]
  exact integral_mono hf hgp hmajor

lemma theta_bound (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ)^2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
      ‖∑' n : ℕ, a n * Complex.ofReal (∫ y : ℝ, Real.exp (-((n : ℝ) * x * Real.exp (-y) +
        Real.exp y)))‖ ≤ A * Real.exp (-(Real.sqrt x) / 2) := by
  let G := ∫ y : ℝ, Real.exp (-(1 / 8 : ℝ) * y^2)
  have hG : 0 ≤ G := integral_nonneg fun _ => (Real.exp_pos _).le
  let B : ℝ := (4 / (1 / 2 : ℝ))^4
  have hB : 0 ≤ B := by positivity
  let v := fun n : ℕ => ‖a n‖ / (n : ℝ)^2
  have hv : ∀ n, 0 ≤ v n := by intro n; dsimp [v]; positivity
  refine ⟨(∑' n, v n) * (G * B), mul_nonneg (tsum_nonneg hv) (mul_nonneg hG hB), ?_⟩
  intro x hx
  let e := Real.exp (-(Real.sqrt x) / 2)
  let F : ℕ → ℂ := fun n => a n * Complex.ofReal (∫ y : ℝ, Real.exp (-((n : ℝ) * x * Real.exp (-y) +
    Real.exp y)))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hmajor (n : ℕ) : ‖F n‖ ≤ v n * (G * B * e) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, v, ha0]
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hx0 : 0 ≤ x := by linarith
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hnx : 1 ≤ (n : ℝ) * x := one_le_mul_of_one_le_of_one_le hn1 hx
    have hn_sqrt : 1 ≤ Real.sqrt (n : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
    have hx_sqrt : 1 ≤ Real.sqrt x := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
    have hs1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * x) := by
      rw [Real.sqrt_mul hn0]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hx_sqrt
    have hs2 : Real.sqrt x ≤ Real.sqrt ((n : ℝ) * x) := by
      rw [Real.sqrt_mul hn0]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hn_sqrt
    have h4 : (Real.sqrt (n : ℝ))^4 = (n : ℝ)^2 := by
      rw [show (Real.sqrt (n : ℝ))^4 = ((Real.sqrt (n : ℝ))^2)^2 by ring, Real.sq_sqrt hn0]
    have hwt : Real.exp (-(Real.sqrt (n : ℝ)) / 2) ≤ B / (n : ℝ)^2 := by
      apply (le_div_iff₀ (show 0 < (n : ℝ)^2 by positivity)).2
      rw [mul_comm, ← h4, show -(Real.sqrt (n : ℝ)) / 2 = -(1 / 2 * Real.sqrt (n : ℝ)) by ring]
      exact fourth_mul_exp_le (Real.sqrt_nonneg _) (by norm_num)
    have hexp : Real.exp (-Real.sqrt ((n : ℝ) * x)) ≤
        Real.exp (-(Real.sqrt (n : ℝ)) / 2) * e := by
      dsimp only [e]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    change ‖a n * Complex.ofReal (∫ y : ℝ, Real.exp (-((n : ℝ) * x * Real.exp (-y) +
      Real.exp y)))‖ ≤ _
    rw [norm_mul, Complex.norm_real]
    calc
      _ ≤ ‖a n‖ * (G * Real.exp (-Real.sqrt ((n : ℝ) * x))) :=
        mul_le_mul_of_nonneg_left (kernel_bound _ hnx) (norm_nonneg _)
      _ ≤ ‖a n‖ * (G * ((B / (n : ℝ)^2) * e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hexp.trans (mul_le_mul_of_nonneg_right hwt he)) hG) (norm_nonneg _)
      _ = _ := by dsimp only [v]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hs : Summable fun n => v n * (G * B * e) := ha.mul_right _
  have hF := hs.of_nonneg_of_le (fun n => norm_nonneg (F n)) hmajor
  change ‖∑' n, F n‖ ≤ (∑' n, v n) * (G * B) * e
  calc
    _ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hF
    _ ≤ ∑' n, v n * (G * B * e) := hF.tsum_le_tsum hmajor hs
    _ = _ := by rw [tsum_mul_right]; ring

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd
  let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  let W := fun t : ℝ => ∫ y : ℝ, Real.exp (-(t * Real.exp (-y) + Real.exp y))
  let θ := fun x : ℝ => ∑' n : ℕ, a n * (W (n * x) : ℂ)
  have ha0 : a 0 = 0 := by simp [a]
  obtain ⟨A, hA, hθ⟩ := theta_bound a ha0 (h1 K E hd)
  have hlarge (x : ℝ) (hx : 1 ≤ x) : ‖θ x‖ ≤ A * Real.exp (-(Real.sqrt x) / 2) := hθ x hx
  obtain ⟨D, ε, hD, hInv⟩ := h2 K E hd
  have hinv (x : ℝ) (hx : 0 < x) : θ x = ε * ((D / x^2 : ℝ) : ℂ) * θ (D / x) := hInv x hx
  let b := Real.sqrt D / 4
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨0, Fin.elim0, Fin.elim0, b, 1 / 2, fun j => j.elim0, hb, by norm_num, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  change θ =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => Real.exp (-b * x ^ (-(1 / 2) : ℝ)))
  apply IsBigO.of_bound (‖ε‖ * D * A * (4 / b)^4)
  filter_upwards [Ioo_mem_nhdsGT hD] with x hx
  let r := x ^ (-(1 / 2) : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg hx.1.le _
  have hrpow : r^4 = (x^2)⁻¹ := by
    dsimp only [r]
    rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow, inv_pow,
      show (Real.sqrt x)^4 = ((Real.sqrt x)^2)^2 by ring, Real.sq_sqrt hx.1.le]
  have hroot : Real.sqrt (D / x) = Real.sqrt D * r := by
    dsimp only [r]
    rw [Real.sqrt_div hD.le, Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hexp : -(Real.sqrt (D / x)) / 2 = -(b * r) + -(b * r) := by
    rw [hroot]
    dsimp only [b]
    ring
  have hdiv : 1 ≤ D / x := (one_le_div hx.1).2 hx.2.le
  have hE : 0 ≤ D / x^2 := by positivity
  change ‖θ x‖ ≤ ‖ε‖ * D * A * (4 / b)^4 * ‖Real.exp (-b * r)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, neg_mul]
  calc
    ‖θ x‖ = ‖ε‖ * (D / x^2) * ‖θ (D / x)‖ := by
      rw [hinv x hx.1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE]
    _ ≤ ‖ε‖ * (D / x^2) * (A * Real.exp (-(Real.sqrt (D / x)) / 2)) :=
      mul_le_mul_of_nonneg_left (hlarge _ hdiv) (mul_nonneg (norm_nonneg _) hE)
    _ = ‖ε‖ * D * A * (r^4 * Real.exp (-(b * r))) * Real.exp (-(b * r)) := by
      rw [hexp, Real.exp_add, div_eq_mul_inv, ← hrpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fourth_mul_exp_le hr hb) (by positivity)) (Real.exp_pos _).le

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H1_R1
