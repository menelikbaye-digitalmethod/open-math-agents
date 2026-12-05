import OMAStatements.S_oeis_a301710
import Mathlib

namespace OMA.S_oeis_a301710
open PowerSeries

def g (r : ℕ) : ℚ := if r = 1 then -2 else if r = 3 then 2 else 0

noncomputable def Pn : PowerSeries ℚ := X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 3 * X + 1
noncomputable def Qn : PowerSeries ℚ := (X ^ 2 + 1) * (X - 1) ^ 2

lemma Qinv : (Pn * Qn⁻¹) * Qn = Pn := by
  have h : constantCoeff Qn ≠ 0 := by
    unfold Qn; simp
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]

lemma a_def (n : ℕ) : a n = coeff n (Pn * Qn⁻¹) := rfl

/-- Opaque name for the quotient series, so coefficient decompositions keep the atom `A`. -/
noncomputable def A : PowerSeries ℚ := Pn * Qn⁻¹

lemma A_mul : A * Qn = Pn := Qinv

lemma a_A (k : ℕ) : a k = coeff k A := rfl

lemma Pn_eq : Pn = X ^ 4 + C (3:ℚ) * X ^ 3 + C 3 * X ^ 2 + C 3 * X ^ 1 + 1 := by
  unfold Pn; simp only [map_ofNat, pow_one]

lemma Qn_eq2 : Qn = X ^ 4 - X ^ 3 * C (2:ℚ) + X ^ 2 * C 2 - X ^ 1 * C 2 + 1 := by
  unfold Qn; simp only [map_ofNat, pow_one]; ring

lemma rec (n : ℕ) : a (n + 4) - 2 * a (n + 3) + 2 * a (n + 2) - 2 * a (n + 1) + a n = if n = 0 then 1 else 0 := by
  have h := congrArg (coeff (n + 4)) A_mul
  rw [Qn_eq2, Pn_eq] at h
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub] at h
  simp only [a_A]
  simp [coeff_X_pow] at h
  linarith

lemma hQc : constantCoeff Qn = 1 := by unfold Qn; simp

lemma a0 : a 0 = 1 := by
  rw [a_def, coeff_zero_eq_constantCoeff_apply]
  simp [Pn, hQc]

lemma a1 : a 1 = 5 := by
  have h := congrArg (coeff 1) A_mul
  rw [Qn_eq2, Pn_eq] at h
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub] at h
  simp [coeff_X_pow] at h
  have h0 := a0
  rw [a_A, coeff_zero_eq_constantCoeff_apply] at h0
  rw [a_A]
  linarith

lemma a2 : a 2 = 11 := by
  have h := congrArg (coeff 2) A_mul
  rw [Qn_eq2, Pn_eq] at h
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub] at h
  simp [coeff_X_pow] at h
  have h0 := a0; have h1 := a1
  rw [a_A, coeff_zero_eq_constantCoeff_apply] at h0
  rw [a_A] at h1 ⊢
  linarith

lemma a3 : a 3 = 17 := by
  have h := congrArg (coeff 3) A_mul
  rw [Qn_eq2, Pn_eq] at h
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub] at h
  simp [coeff_X_pow] at h
  have h0 := a0; have h1 := a1; have h2 := a2
  rw [a_A, coeff_zero_eq_constantCoeff_apply] at h0
  rw [a_A] at h1 h2 ⊢
  linarith

lemma a4 : a 4 = 22 := by
  have := rec 0
  rw [a0, a1, a2, a3] at this
  simp at this
  linarith

lemma closed (n : ℕ) (hn : 1 ≤ n) : 4 * a n = 22 * (n : ℚ) + g (n % 4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 4
    · interval_cases n
      · rw [a1]; norm_num [g]
      · rw [a2]; norm_num [g]
      · rw [a3]; norm_num [g]
      · rw [a4]; norm_num [g]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have r := rec m
      have hm : m ≠ 0 := by omega
      simp [hm] at r
      have i0 := ih m (by omega) (by omega)
      have i1 := ih (m + 1) (by omega) (by omega)
      have i2 := ih (m + 2) (by omega) (by omega)
      have i3 := ih (m + 3) (by omega) (by omega)
      have h1 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
      have h2 : (m + 2) % 4 = (m % 4 + 2) % 4 := by omega
      have h3 : (m + 3) % 4 = (m % 4 + 3) % 4 := by omega
      have h4 : (m + 4) % 4 = m % 4 := by omega
      rw [h1] at i1
      rw [h2] at i2
      rw [h3] at i3
      rw [h4]
      push_cast at *
      have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hm4 with h | h | h | h <;> rw [h] at i0 i1 i2 i3 ⊢ <;> norm_num [g] at i0 i1 i2 i3 ⊢ <;> linarith

end OMA.S_oeis_a301710

theorem OMA.solution : type_of% @OMA.S_oeis_a301710.main := by
  intro n hn
  have h := OMA.S_oeis_a301710.closed n hn
  have hq : (OMA.S_oeis_a301710.a n : ℚ) = (22 * (n : ℚ) + OMA.S_oeis_a301710.g (n % 4)) / 4 := by linarith
  have hc : ((OMA.S_oeis_a301710.a n : ℚ) : ℂ) = (22 * (n : ℂ) + ((OMA.S_oeis_a301710.g (n % 4) : ℚ) : ℂ)) / 4 := by
    rw [hq]; push_cast; ring
  rw [hc]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have e4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have e4' : (-Complex.I) ^ 4 = 1 := by rw [neg_pow]; norm_num [e4]
  have hmod : (4 * k + r) % 4 = r := by omega
  rw [hmod]
  have p1 : Complex.I ^ (1 + (4 * k + r)) = Complex.I ^ (1 + r) := by
    rw [show 1 + (4 * k + r) = (1 + r) + 4 * k by ring, pow_add, pow_mul, e4, one_pow, mul_one]
  have p2 : (-Complex.I) ^ (1 + (4 * k + r)) = (-Complex.I) ^ (1 + r) := by
    rw [show 1 + (4 * k + r) = (1 + r) + 4 * k by ring, pow_add, pow_mul, e4', one_pow, mul_one]
  rw [p1, p2]
  interval_cases r
  all_goals
    simp [OMA.S_oeis_a301710.g, pow_succ]
    try push_cast
    try ring_nf
    try simp [Complex.ext_iff]
