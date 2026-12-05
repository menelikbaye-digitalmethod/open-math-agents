import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.Basic

/-!
# Absolute convergence from the divisor form of the Hasse bound

`H1` is the coefficient bound coming from Hasse's estimate: the Dirichlet
coefficients of an elliptic curve satisfy `|a(n)| ≤ d(n) √n`. `H2` is the
elementary divisor bound `d(n) = O(n^ε)` for every positive `ε`. The half-plane
`Re s > 3/2` is then inside the region given by `LSeriesSummable_of_isBigO_rpow`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H1_R1

open Filter Asymptotics Real Nat

lemma summable_of_divisor_sqrt {f : ℕ → ℂ}
    (hcoeff : ∀ n, n ≠ 0 → ‖f n‖ ≤ ((divisors n).card : ℝ) * sqrt (n : ℝ))
    (hdiv : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => ((divisors n).card : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ε)
    {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) : LSeriesSummable f s := by
  let ε : ℝ := (s.re - 3 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hxlt : 3 / 2 + ε < s.re := by dsimp [ε]; linarith
  have hpow : (3 / 2 + ε) - 1 = 1 / 2 + ε := by ring
  have hO : f =O[atTop] fun n : ℕ => (n : ℝ) ^ ((3 / 2 + ε) - 1) := by
    rw [hpow]
    rw [isBigO_iff]
    obtain ⟨C, hC⟩ := (isBigO_iff).mp (hdiv ε hε)
    refine ⟨max C 0, ?_⟩
    filter_upwards [hC, eventually_gt_atTop 0] with n hn hpos
    have hnn : ((divisors n).card : ℝ) ≤ max C 0 * (n : ℝ) ^ ε := by
      have hraw : ‖((divisors n).card : ℝ)‖ ≤ C * ‖(n : ℝ) ^ ε‖ := hn
      have hposε : 0 ≤ (n : ℝ) ^ ε := rpow_nonneg (cast_nonneg _) _
      rw [Real.norm_eq_abs, abs_of_nonneg (cast_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg hposε] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hposε)
    have hsqrt : sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := sqrt_eq_rpow _
    calc
      ‖f n‖ ≤ ((divisors n).card : ℝ) * sqrt (n : ℝ) := hcoeff n (by omega)
      _ = ((divisors n).card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hsqrt]
      _ ≤ (max C 0 * (n : ℝ) ^ ε) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hnn (rpow_nonneg (cast_nonneg _) _)
      _ = max C 0 * ((n : ℝ) ^ ε * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = max C 0 * (n : ℝ) ^ (1 / 2 + ε) := by
        rw [mul_comm ((n : ℝ) ^ ε), rpow_add (cast_pos.mpr hpos)]
      _ = max C 0 * ‖(n : ℝ) ^ (1 / 2 + ε)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (cast_nonneg _) _)]
  exact LSeriesSummable_of_isBigO_rpow hxlt hO

/-- Hasse's bound in divisor form: `|a(n)| ≤ d(n) √n` for `n ≥ 1`. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
  n ≠ 0 → ‖(E.LFunction n : ℂ)‖ ≤ ((divisors n).card : ℝ) * sqrt (n : ℝ)

/-- The divisor function grows slower than every positive power of `n`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε →
  (fun n : ℕ => ((divisors n).card : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ε

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro hCoeff hDiv E _ s hs
  exact summable_of_divisor_sqrt (fun n hn => hCoeff E n hn) hDiv hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H1_R1
