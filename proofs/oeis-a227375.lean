import OMAStatements.S_oeis_a227375
import Mathlib

/-!
# OEIS A227375: the continued fraction 1/(1 - x(1-x^6)/(1 - x^2(1-x^7)/(1 - ...))) equals Mathar's rational generating function

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Put S = 1 + x + x^2 + x^3 and Q_k = 1 - S x^k + x^2 S x^(2k). Polynomial identity: Q_(k+1) - x^k
Q_(k+2) = (1 - x^(k+4)) Q_k (compare coefficients of powers of t = x^k, using xS + 1 = S + x^4).
Hence the series F_k = Q_(k+1) / ((1 - x^(k+4)) Q_k) satisfy F_k = 1/(1 - x^k (1 - x^(k+5))
F_(k+1)), the recursion of the continued fraction. Stabilization: for series U, V, if x^r divides U
- V then x^(r+k) divides 1/(1 - x^k(1-x^(k+5))U) - 1/(1 - x^k(1-x^(k+5))V); F_(d+1) - 1 has zero
constant term, so the depth-d truncation starting at level 1 differs from F_1 by a multiple of x^(1
+ d(d+1)/2), in particular it agrees through degree d. Finally Q_1 = x^7+x^6+x^5-x^3-x^2-x+1 and Q_2
= (x^4+x-1)(x^5+x^4+x^3-x-1), and 1 - x^5 = -(x-1)(x^4+x^3+x^2+x+1), so F_1 is the conjectured
function.
-/

open OMA.S_oeis_a227375

namespace OMA.A227375Proof

open PowerSeries

noncomputable def S : PowerSeries ℚ := 1 + X + X ^ 2 + X ^ 3

noncomputable def Q (k : ℕ) : PowerSeries ℚ :=
  1 - S * X ^ k + X ^ 2 * S * X ^ (2 * k)

noncomputable def F (k : ℕ) : PowerSeries ℚ :=
  Q (k + 1) * ((1 - X ^ (k + 4)) * Q k)⁻¹

lemma Q_identity (k : ℕ) :
    Q (k + 1) - X ^ k * Q (k + 2) = (1 - X ^ (k + 4)) * Q k := by
  simp only [Q, S, Nat.mul_add, pow_add, pow_mul]
  ring

lemma Q_constant (k : ℕ) (hk : 1 ≤ k) : constantCoeff (Q k) = 1 := by
  simp [Q, show k ≠ 0 by omega]

lemma factor_constant (k : ℕ) (hk : 1 ≤ k) :
    constantCoeff (1 - (X : PowerSeries ℚ) ^ k) = 1 := by
  simp [show k ≠ 0 by omega]

lemma F_constant (k : ℕ) (hk : 1 ≤ k) : constantCoeff (F k) = 1 := by
  simp only [F, map_mul, constantCoeff_inv]
  rw [Q_constant _ (by omega), Q_constant _ hk, factor_constant _ (by omega)]
  norm_num

lemma denominator_constant (k : ℕ) (hk : 1 ≤ k) (U : PowerSeries ℚ) :
    constantCoeff (1 - X ^ k * (1 - X ^ (k + 5)) * U) = 1 := by
  simp [show k ≠ 0 by omega]

lemma F_step (k : ℕ) (hk : 1 ≤ k) :
    F k = (1 - X ^ k * (1 - X ^ (k + 5)) * F (k + 1))⁻¹ := by
  have hQ : constantCoeff (Q (k + 1)) ≠ 0 := by
    rw [Q_constant _ (by omega)]
    norm_num
  have hD : constantCoeff ((1 - (X : PowerSeries ℚ) ^ (k + 4)) * Q k) ≠ 0 := by
    rw [map_mul, factor_constant _ (by omega), Q_constant _ hk]
    norm_num
  have hE : constantCoeff (1 - (X : PowerSeries ℚ) ^ (k + 5)) ≠ 0 := by
    rw [factor_constant _ (by omega)]
    norm_num
  have hq := PowerSeries.mul_inv_cancel (Q (k + 1)) hQ
  have hd := PowerSeries.mul_inv_cancel ((1 - (X : PowerSeries ℚ) ^ (k + 4)) * Q k) hD
  have he := PowerSeries.mul_inv_cancel (1 - (X : PowerSeries ℚ) ^ (k + 5)) hE
  have htail : (1 - X ^ (k + 5)) * F (k + 1) = Q (k + 2) * (Q (k + 1))⁻¹ := by
    simp only [F, show k + 1 + 1 = k + 2 by omega,
      show k + 1 + 4 = k + 5 by omega, PowerSeries.mul_inv_rev]
    linear_combination (Q (k+2) * (Q (k+1))⁻¹) * he
  have hden : 1 - X ^ k * (1 - X ^ (k + 5)) * F (k + 1) =
      ((1 - X ^ (k + 4)) * Q k) * (Q (k + 1))⁻¹ := by
    calc
      _ = 1 - X ^ k * (Q (k + 2) * (Q (k + 1))⁻¹) := by
        rw [mul_assoc (X ^ k), htail]
      _ = (Q (k + 1) - X ^ k * Q (k + 2)) * (Q (k + 1))⁻¹ := by
        rw [sub_mul, hq]
        ring
      _ = _ := by rw [Q_identity]
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by
    rw [denominator_constant _ hk]
    norm_num)).2
  rw [hden, F]
  linear_combination (((1-X^(k+4))*Q k) * ((1-X^(k+4))*Q k)⁻¹) * hq + hd

lemma inverse_difference (a b : PowerSeries ℚ)
    (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) :
    a⁻¹ - b⁻¹ = (b - a) * a⁻¹ * b⁻¹ := by
  have ha' := PowerSeries.mul_inv_cancel a ha
  have hb' := PowerSeries.mul_inv_cancel b hb
  linear_combination b⁻¹ * ha' - a⁻¹ * hb'

lemma step_dvd (k r : ℕ) (hk : 1 ≤ k) (U V : PowerSeries ℚ)
    (h : (X : PowerSeries ℚ) ^ r ∣ U - V) :
    (X : PowerSeries ℚ) ^ (r + k) ∣
      (1 - X ^ k * (1 - X ^ (k + 5)) * U)⁻¹ -
      (1 - X ^ k * (1 - X ^ (k + 5)) * V)⁻¹ := by
  rw [inverse_difference _ _ (by rw [denominator_constant _ hk]; norm_num)
    (by rw [denominator_constant _ hk]; norm_num)]
  obtain ⟨W, hW⟩ := h
  have hdiff : (1 - X ^ k * (1 - X ^ (k + 5)) * V) -
      (1 - X ^ k * (1 - X ^ (k + 5)) * U) =
      X ^ k * (1 - X ^ (k + 5)) * (U - V) := by ring
  rw [hdiff, hW]
  refine ⟨(1 - X ^ (k + 5)) * W *
    (1 - X ^ k * (1 - X ^ (k + 5)) * U)⁻¹ *
    (1 - X ^ k * (1 - X ^ (k + 5)) * V)⁻¹, ?_⟩
  rw [pow_add]
  ring

lemma cf_dvd (d k : ℕ) (hk : 1 ≤ k) :
    (X : PowerSeries ℚ) ^ (d + 1) ∣ cf d k - F k := by
  induction d generalizing k with
  | zero =>
      simp only [cf, zero_add, pow_one]
      apply X_dvd_iff.mpr
      rw [map_sub, map_one, F_constant _ hk, sub_self]
  | succ d ih =>
      have h := step_dvd k (d + 1) hk (cf d (k + 1)) (F (k + 1))
        (ih (k + 1) (by omega))
      rw [← F_step _ hk] at h
      change (X : PowerSeries ℚ) ^ (d + 1 + 1) ∣
        (1 - X ^ k * (1 - X ^ (k + 5)) * cf d (k + 1))⁻¹ - F k
      exact dvd_trans (pow_dvd_pow _ (by omega : d + 1 + 1 ≤ d + 1 + k)) h

lemma F_one : F 1 = conjectured := by
  have hQ1 : Q 1 = (X : PowerSeries ℚ) ^ 7 + X ^ 6 + X ^ 5 - X ^ 3 - X ^ 2 - X + 1 := by
    norm_num [Q, S]
    ring
  have hQ2 : Q 2 = ((X : PowerSeries ℚ) ^ 4 + X - 1) *
      (X ^ 5 + X ^ 4 + X ^ 3 - X - 1) := by
    norm_num [Q, S]
    ring
  have hfac : (1 - (X : PowerSeries ℚ) ^ 5) =
      -((X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) := by ring
  have hneg (a : PowerSeries ℚ) : (-a)⁻¹ = -a⁻¹ := by
    simpa using PowerSeries.smul_inv (-1 : ℚ) a
  simp only [F, show 1 + 1 = 2 by omega, show 1 + 4 = 5 by omega, hQ1, hQ2, hfac,
    neg_mul, hneg, conjectured]
  ring

end OMA.A227375Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227375.main := by
  intro n d hnd
  have h := PowerSeries.X_pow_dvd_iff.mp (OMA.A227375Proof.cf_dvd (d + 1) 1 (by omega))
    n (by omega)
  rw [map_sub, sub_eq_zero, OMA.A227375Proof.F_one] at h
  exact h
