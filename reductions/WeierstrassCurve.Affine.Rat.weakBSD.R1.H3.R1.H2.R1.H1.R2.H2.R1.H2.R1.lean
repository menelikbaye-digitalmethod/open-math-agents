import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1
import Mathlib.Analysis.Complex.Exponential

-- Reduction of the rapid decay step at a reduced rational cusp.
-- Credit: @perturbedmuffin

/-!
# A cusp chart and an absolutely convergent Fourier tail

`H1` is the arithmetic input. Given a weight-two cusp form for the curve and an integral
determinant-one matrix with first column `(a,c)`, the inverse chart sends `a/c + iy` to
`−d/c + i/(c² y)`. The weight-two factor is `−1/(c²y²)`. The slash form has a Fourier
expansion with zero constant term and is absolutely convergent at the height corresponding
to `y = 1`. The fixed real phase and the factor `−1/c²` are absorbed in the coefficients.

`H2` is the independent analytic estimate for a zero-constant Fourier tail. Factoring the
first exponential term bounds it by a constant times `exp (−β/y)`. The proof of `main`
uses the `(N+2)`-nd term of the ordinary exponential series to absorb the chart's `y⁻²`
and obtain the exact bound of order `N` on the whole interval `0 < y < 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1

private theorem exp_inverse_le_power {β y : ℝ} (hβ : 0 < β) (hy : 0 < y) (q : ℕ) :
    Real.exp (-β / y) ≤ (q.factorial : ℝ) / β ^ q * y ^ q := by
  rw [neg_div]
  have hfac : 0 < (q.factorial : ℝ) := by positivity
  have he : (β / y) ^ q ≤ Real.exp (β / y) * (q.factorial : ℝ) :=
    (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (β / y) (div_nonneg hβ.le hy.le) q)
  have hprod : (β / y) ^ q * Real.exp (-(β / y)) ≤ (q.factorial : ℝ) := by
    calc
      _ ≤ (Real.exp (β / y) * (q.factorial : ℝ)) * Real.exp (-(β / y)) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = _ := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [div_pow, div_mul_eq_mul_div] at hprod
  have hmul := (div_le_iff₀ (pow_pos hy q)).mp hprod
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hβ q)).mpr (by simpa only [mul_comm (Real.exp (-(β / y)))] using hmul)

/-- The arithmetic cusp expansion with absolute convergence at reciprocal height one. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a c : ℕ),
    0 < c → a < c → Nat.Coprime a c →
    ∃ (β : ℝ) (b : ℕ → ℂ), 0 < β ∧ b 0 = 0 ∧
      Summable (fun n : ℕ => ‖b n‖ * Real.exp (-(β * (n : ℝ)))) ∧
      ∀ y : ℝ, 0 < y → y < 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
            (Real.exp (-(2 * Real.pi * n * y)) : ℂ))) =
          (∑' n : ℕ, b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)) / (y : ℂ) ^ 2

/-- A convergent Fourier tail with zero constant term decays at the first exponential rate. -/
def H2 : Prop :=
  ∀ (β : ℝ) (b : ℕ → ℂ), 0 < β → b 0 = 0 →
    Summable (fun n : ℕ => ‖b n‖ * Real.exp (-(β * (n : ℝ)))) →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ, 0 < y → y < 1 →
      ‖∑' n : ℕ, b n * (Real.exp (-(β * (n : ℝ)) / y) : ℂ)‖ ≤ D * Real.exp (-β / y)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro chart tail E hE a c hc ha hac N
  obtain ⟨β, b, hβ, hb, hs, hchart⟩ := chart E a c hc ha hac
  obtain ⟨D, hD, htail⟩ := tail β b hβ hb hs
  let A : ℝ := ((N + 2).factorial : ℝ) / β ^ (N + 2)
  refine ⟨D * A, by dsimp [A]; positivity, fun y hy hy1 => ?_⟩
  rw [hchart y hy hy1, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  apply (div_le_iff₀ (pow_pos hy 2)).mpr
  calc
    _ ≤ D * Real.exp (-β / y) := htail y hy hy1
    _ ≤ D * (A * y ^ (N + 2)) := mul_le_mul_of_nonneg_left (exp_inverse_le_power hβ hy (N + 2)) hD
    _ = (D * A) * y ^ N * y ^ 2 := by rw [pow_add]; ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1_H2_R1
