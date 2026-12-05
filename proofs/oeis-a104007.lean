import OMAStatements.S_oeis_a104007
import Mathlib

namespace OMA.A104007Proof

open OMA.S_oeis_a104007 PowerSeries

private noncomputable def v : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-2 : ℚ) ^ n * bernoulli n / (2 * (n.factorial : ℚ))

private noncomputable def E : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-2 : ℚ) ^ n / (n.factorial : ℚ)

private lemma u_mul_v : u * v = 1 := by
  ext m
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v =
        ((-2 : ℚ) ^ m / ((m + 1).factorial : ℚ)) *
          (((m + 1).choose p.2 : ℚ) * bernoulli p.2) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [u, v, PowerSeries.coeff_mk]
    have hp12 : p.1 + 1 + p.2 = m + 1 := by omega
    have hchoose : (((m + 1).choose p.2 : ℚ) * (p.2.factorial : ℚ) *
        ((p.1 + 1).factorial : ℚ)) = ((m + 1).factorial : ℚ) := by
      have hsub : m + 1 - p.2 = p.1 + 1 := by omega
      have hnat : (m + 1).choose p.2 * p.2.factorial * (p.1 + 1).factorial = (m + 1).factorial := by
        rw [← hsub]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      exact_mod_cast hnat
    have hpow : -((-2 : ℚ) ^ (p.1 + 1)) * (-2 : ℚ) ^ p.2 = 2 * (-2 : ℚ) ^ m := by
      rw [pow_succ']
      have hadd : (-2 : ℚ) ^ p.1 * (-2 : ℚ) ^ p.2 = (-2 : ℚ) ^ m := by
        rw [← pow_add, hp]
      linear_combination -(-2 : ℚ) * hadd
    have hf1 : ((p.1 + 1).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : (p.2.factorial : ℚ) ≠ 0 := by positivity
    have hfm : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have hc_ne : ((m + 1).choose p.2 : ℚ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (by omega : p.2 ≤ m + 1)).ne'
    rw [← hchoose]
    field_simp
    linear_combination bernoulli p.2 * hpow
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun _ j => ((m + 1).choose j : ℚ) * bernoulli j) m]
  have hrefl : ∑ k ∈ Finset.range (m + 1), ((m + 1).choose (m - k) : ℚ) * bernoulli (m - k) =
      ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℚ) * bernoulli k := by
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun k => ((m + 1).choose k : ℚ) * bernoulli k) (m + 1))
  rw [hrefl, sum_bernoulli (m + 1)]
  cases m with
  | zero => simp
  | succ m => simp

private lemma inv_u_eq_v : u⁻¹ = v := by
  have huv : u * v = 1 := u_mul_v
  have hu_inv : u⁻¹ * u = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_inv_cancel u (by
      have h0 : PowerSeries.constantCoeff u = 2 := by simp [u]
      rw [h0]
      norm_num)
  calc u⁻¹ = u⁻¹ * 1 := (mul_one _).symm
    _ = u⁻¹ * (u * v) := by rw [huv]
    _ = (u⁻¹ * u) * v := (mul_assoc _ _ _).symm
    _ = 1 * v := by rw [hu_inv]
    _ = v := one_mul _

private lemma X_mul_u_eq : (PowerSeries.X : PowerSeries ℚ) * u = 1 - E := by
  ext n
  cases n with
  | zero =>
    simp [E, PowerSeries.coeff_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [u, E, neg_div]

private lemma deriv_E_eq : PowerSeries.derivative ℚ E = -((2 : ℚ) • E) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [E, map_neg, map_smul, PowerSeries.coeff_mk, smul_eq_mul]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac, pow_succ']
  field_simp

private lemma deriv_X_eq : PowerSeries.derivative ℚ (PowerSeries.X : PowerSeries ℚ) = 1 := by
  ext n
  rw [PowerSeries.coeff_derivative]
  cases n with
  | zero => simp [PowerSeries.coeff_X]
  | succ n => simp [PowerSeries.coeff_X]

private lemma two_mul_v_sq :
    2 * v ^ 2 = v + 2 * PowerSeries.X * v - PowerSeries.X * PowerSeries.derivative ℚ v := by
  have h1 : PowerSeries.derivative ℚ ((PowerSeries.X : PowerSeries ℚ) * u) =
      PowerSeries.derivative ℚ (1 - E) := congrArg (PowerSeries.derivative ℚ) X_mul_u_eq
  rw [Derivation.leibniz, deriv_X_eq, map_sub, Derivation.map_one_eq_zero, deriv_E_eq] at h1
  simp only [smul_eq_mul, mul_one, zero_sub, neg_neg] at h1
  have h2 : PowerSeries.derivative ℚ (u * v) = PowerSeries.derivative ℚ 1 :=
    congrArg (PowerSeries.derivative ℚ) u_mul_v
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h2
  simp only [smul_eq_mul] at h2
  have hX_du : v ^ 2 * (PowerSeries.X * PowerSeries.derivative ℚ u) =
      - (PowerSeries.X * PowerSeries.derivative ℚ v) := by
    calc v ^ 2 * (PowerSeries.X * PowerSeries.derivative ℚ u)
        = PowerSeries.X * (v * (v * PowerSeries.derivative ℚ u)) := by ring
      _ = PowerSeries.X * (v * (- (u * PowerSeries.derivative ℚ v))) := by
          congr 2; linear_combination h2
      _ = - (PowerSeries.X * ((u * v) * PowerSeries.derivative ℚ v)) := by ring
      _ = - (PowerSeries.X * PowerSeries.derivative ℚ v) := by rw [u_mul_v, one_mul]
  have h2E_eq : (2 : ℚ) • E = 2 * E := by rw [two_smul, two_mul]
  rw [h2E_eq] at h1
  have h_mul : v ^ 2 * (PowerSeries.X * PowerSeries.derivative ℚ u + u) =
      v ^ 2 * (2 * E) := by
    rw [h1]
  have hE_eq : 2 * E = 2 - 2 * PowerSeries.X * u := by
    linear_combination 2 * X_mul_u_eq
  rw [hE_eq] at h_mul
  have h_uv : v ^ 2 * u = v := by
    calc v ^ 2 * u = (u * v) * v := by ring
      _ = v := by rw [u_mul_v, one_mul]
  have h_uv2 : v ^ 2 * (2 - 2 * PowerSeries.X * u) = 2 * v ^ 2 - 2 * PowerSeries.X * v := by
    calc v ^ 2 * (2 - 2 * PowerSeries.X * u)
        = 2 * v ^ 2 - 2 * PowerSeries.X * (v ^ 2 * u) := by ring
      _ = 2 * v ^ 2 - 2 * PowerSeries.X * v := by rw [h_uv]
  rw [mul_add, hX_du, h_uv, h_uv2] at h_mul
  linear_combination -h_mul

theorem main_proof : ∀ n : ℕ, a (2 * n + 1) = A002432 n := by
  intro n
  unfold a A002432
  rw [inv_u_eq_v]
  have hcoeff : 2 * PowerSeries.coeff (2 * n + 1) (v ^ 2) =
      PowerSeries.coeff (2 * n + 1) v +
        2 * PowerSeries.coeff (2 * n) v -
        ((2 * n + 1 : ℕ) : ℚ) * PowerSeries.coeff (2 * n + 1) v := by
    have h := congrArg (PowerSeries.coeff (2 * n + 1)) two_mul_v_sq
    simp only [map_add, map_sub] at h
    have hc1 : PowerSeries.coeff (2 * n + 1) (2 * v ^ 2) =
        2 * PowerSeries.coeff (2 * n + 1) (v ^ 2) := by
      rw [show (2 : PowerSeries ℚ) * v ^ 2 = PowerSeries.C 2 * v ^ 2 from rfl,
        PowerSeries.coeff_C_mul]
    have hc2 : PowerSeries.coeff (2 * n + 1) (2 * PowerSeries.X * v) =
        2 * PowerSeries.coeff (2 * n) v := by
      rw [mul_assoc, show (2 : PowerSeries ℚ) * (PowerSeries.X * v) =
        PowerSeries.C 2 * (PowerSeries.X * v) from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    have hc3 : PowerSeries.coeff (2 * n + 1) (PowerSeries.X * PowerSeries.derivative ℚ v) =
        ((2 * n + 1 : ℕ) : ℚ) * PowerSeries.coeff (2 * n + 1) v := by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
    rw [hc1, hc2, hc3] at h
    exact h
  cases n with
  | zero =>
    have hv0 : PowerSeries.coeff 0 v = 1 / 2 := by
      simp [v, bernoulli_zero]
    have hv1 : PowerSeries.coeff 1 v = 1 / 2 := by
      simp [v, bernoulli_one]
      norm_num
    have hval : PowerSeries.coeff 1 (v ^ 2) = 1 / 2 := by
      simp only [mul_zero, zero_add] at hcoeff
      rw [hv0, hv1] at hcoeff
      linarith
    have hzr : zetaRatio 0 = -1 / 2 := by simp [zetaRatio]
    rw [hval, hzr]
    norm_num
  | succ n =>
    have hodd : Odd (2 * (n + 1) + 1) := ⟨n + 1, by omega⟩
    have hv_odd : PowerSeries.coeff (2 * (n + 1) + 1) v = 0 := by
      simp [v, bernoulli_eq_zero_of_odd hodd (by omega)]
    rw [hv_odd, zero_add, mul_zero, sub_zero] at hcoeff
    have hval : PowerSeries.coeff (2 * (n + 1) + 1) (v ^ 2) =
        PowerSeries.coeff (2 * (n + 1)) v := by linarith
    have hv_even : PowerSeries.coeff (2 * (n + 1)) v =
        bernoulli (2 * (n + 1)) * 2 ^ (2 * (n + 1) - 1) / ((2 * (n + 1)).factorial : ℚ) := by
      simp only [v, PowerSeries.coeff_mk]
      have hneg : (-2 : ℚ) ^ (2 * (n + 1)) = 2 ^ (2 * (n + 1)) := by
        rw [pow_mul, pow_mul]
        norm_num
      have h2pow : (2 : ℚ) ^ (2 * (n + 1)) = 2 * 2 ^ (2 * (n + 1) - 1) := by
        rw [← pow_succ']
        congr 1
      rw [hneg, h2pow]
      have hf : ((2 * (n + 1)).factorial : ℚ) ≠ 0 := by positivity
      field_simp
    have hzr : zetaRatio (n + 1) =
        (-1 : ℚ) ^ n * (bernoulli (2 * (n + 1)) * 2 ^ (2 * (n + 1) - 1) /
          ((2 * (n + 1)).factorial : ℚ)) := by
      simp only [zetaRatio, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      ring
    rw [hval, hv_even, hzr]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : (-1 : ℚ) ^ n = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
      rw [h1, one_mul]
    · have h1 : (-1 : ℚ) ^ n = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
      rw [h1, neg_one_mul, Rat.den_neg_eq_den]

end OMA.A104007Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a104007.main :=
  OMA.A104007Proof.main_proof
