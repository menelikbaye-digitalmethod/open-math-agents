import OMAStatements.S_oeis_a207433
import Mathlib

namespace OMA.A207433Proof

open PowerSeries

section Alg

variable {R : Type*} [CommRing R]

private def P (q : R) (m : ℕ) : R :=
  ∏ j ∈ Finset.Icc 1 m, (q ^ j - 1)

private def T (q qi : R) (k n : ℕ) : R :=
  qi ^ (n ^ 2) * ∏ j ∈ Finset.Icc 1 n, (q ^ (2 * k + 2 * j - 1) - 1)

private def U (q qi : R) (k M : ℕ) : R :=
  ∑ n ∈ Finset.range (M + 1), T q qi k n

private def B (q qi : R) (k M : ℕ) : R :=
  qi ^ (M ^ 2) * ∏ j ∈ Finset.Icc 1 (M + 1), (q ^ (2 * k + 2 * j - 1) - 1)

private def E (q : R) (k r : ℕ) : R :=
  ∏ j ∈ Finset.Icc 1 (2 * r), (q ^ (2 * k + j) - 1)

private lemma prod_Icc_shift (m : ℕ) (f : ℕ → R) :
    ∏ j ∈ Finset.Icc 1 (m + 1), f j = f 1 * ∏ j ∈ Finset.Icc 1 m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega), mul_assoc]

private lemma E_succ_left (q : R) (k r : ℕ) :
    E q k (r + 1) = (q ^ (2 * k + 1) - 1) * (q ^ (2 * k + 2) - 1) * E q (k + 1) r := by
  unfold E
  rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, prod_Icc_shift, prod_Icc_shift]
  have hsh : ∀ j, q ^ (2 * k + (j + 1 + 1)) - 1 = q ^ (2 * (k + 1) + j) - 1 := by
    intro j; congr 2; omega
  simp_rw [hsh]
  ring

private lemma E_zero_eq_P (q : R) (r : ℕ) : E q 0 r = P q (2 * r) := by
  unfold E P
  simp

private lemma step_diff (q qi : R) (hq : q * qi = 1) (k m : ℕ) :
    T q qi k (m + 1) + B q qi k (m + 1) - B q qi k m =
      (q ^ (2 * k + 1) - 1) * (q ^ (2 * k + 2) - 1) * T q qi (k + 1) m := by
  set Pprod : R := ∏ j ∈ Finset.Icc 1 (m + 1), (q ^ (2 * k + 2 * j - 1) - 1)
  have hT : T q qi k (m + 1) = qi ^ ((m + 1) ^ 2) * Pprod := rfl
  have hB1 : B q qi k (m + 1) = qi ^ ((m + 1) ^ 2) * ((q ^ (2 * k + 2 * m + 3) - 1) * Pprod) := by
    unfold B
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hexp : 2 * k + 2 * (m + 1 + 1) - 1 = 2 * k + 2 * m + 3 := by omega
    rw [hexp]
    dsimp [Pprod]
    ring
  have hsum1 : T q qi k (m + 1) + B q qi k (m + 1) =
      qi ^ ((m + 1) ^ 2) * q ^ (2 * k + 2 * m + 3) * Pprod := by
    rw [hT, hB1]; ring
  have hqpow : qi ^ ((m + 1) ^ 2) * q ^ (2 * k + 2 * m + 3) = qi ^ (m ^ 2) * q ^ (2 * k + 2) := by
    have h1 : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    have h2 : 2 * k + 2 * m + 3 = (2 * m + 1) + (2 * k + 2) := by omega
    rw [h1, h2]
    rw [pow_add qi (m ^ 2) (2 * m + 1), pow_add q (2 * m + 1) (2 * k + 2)]
    have hinv : qi ^ (2 * m + 1) * q ^ (2 * m + 1) = 1 := by
      rw [← mul_pow, mul_comm qi q, hq, one_pow]
    calc qi ^ (m ^ 2) * qi ^ (2 * m + 1) * (q ^ (2 * m + 1) * q ^ (2 * k + 2))
        = qi ^ (m ^ 2) * (qi ^ (2 * m + 1) * q ^ (2 * m + 1)) * q ^ (2 * k + 2) := by ring
      _ = qi ^ (m ^ 2) * q ^ (2 * k + 2) := by rw [hinv, mul_one]
  have hPprod : Pprod = (q ^ (2 * k + 1) - 1) *
      ∏ j ∈ Finset.Icc 1 m, (q ^ (2 * (k + 1) + 2 * j - 1) - 1) := by
    dsimp [Pprod]
    rw [prod_Icc_shift]
    have hsh : ∀ j, q ^ (2 * k + 2 * (j + 1) - 1) - 1 = q ^ (2 * (k + 1) + 2 * j - 1) - 1 := by
      intro j; congr 2; omega
    simp_rw [hsh]
    rfl
  rw [hsum1, hqpow]
  have hBm : B q qi k m = qi ^ (m ^ 2) * Pprod := rfl
  rw [hBm]
  calc qi ^ (m ^ 2) * q ^ (2 * k + 2) * Pprod - qi ^ (m ^ 2) * Pprod
      = qi ^ (m ^ 2) * (q ^ (2 * k + 2) - 1) * Pprod := by ring
    _ = (q ^ (2 * k + 1) - 1) * (q ^ (2 * k + 2) - 1) *
          (qi ^ (m ^ 2) * ∏ j ∈ Finset.Icc 1 m, (q ^ (2 * (k + 1) + 2 * j - 1) - 1)) := by
        rw [hPprod]; ring

private lemma U_rec (q qi : R) (hq : q * qi = 1) (k M : ℕ) :
    U q qi k (M + 1) + B q qi k (M + 1) =
      q ^ (2 * k + 1) + (q ^ (2 * k + 1) - 1) * (q ^ (2 * k + 2) - 1) * U q qi (k + 1) M := by
  induction M with
  | zero =>
    have hU1 : U q qi k 1 = U q qi k 0 + T q qi k 1 := Finset.sum_range_succ _ 1
    have hU0 : U q qi k 0 = 1 := by unfold U T; simp
    have hB0 : B q qi k 0 = q ^ (2 * k + 1) - 1 := by unfold B; simp
    have hU1' : U q qi (k + 1) 0 = T q qi (k + 1) 0 := by unfold U; simp
    have hs := step_diff q qi hq k 0
    rw [zero_add] at hs
    rw [hU1, hU0, hU1']
    linear_combination hs + hB0
  | succ M ih =>
    have hU2 : U q qi k (M + 2) = U q qi k (M + 1) + T q qi k (M + 2) :=
      Finset.sum_range_succ _ (M + 2)
    have hU1 : U q qi (k + 1) (M + 1) = U q qi (k + 1) M + T q qi (k + 1) (M + 1) :=
      Finset.sum_range_succ _ (M + 1)
    have hs := step_diff q qi hq k (M + 1)
    rw [hU2, hU1]
    linear_combination ih + hs

private lemma U_iter (q qi : R) (hq : q * qi = 1) :
    ∀ (M k : ℕ), U q qi k M =
      (∑ r ∈ Finset.range (M + 1), q ^ (2 * (k + r) + 1) * E q k r) -
        ∑ r ∈ Finset.range (M + 1), E q k r * B q qi (k + r) (M - r) := by
  intro M
  induction M with
  | zero =>
    intro k
    unfold U T E B
    simp
  | succ M ih =>
    intro k
    have hrec := U_rec q qi hq k M
    rw [ih (k + 1)] at hrec
    set c : R := (q ^ (2 * k + 1) - 1) * (q ^ (2 * k + 2) - 1)
    have hsum1 : ∑ r ∈ Finset.range (M + 2), q ^ (2 * (k + r) + 1) * E q k r =
        q ^ (2 * k + 1) + c * ∑ r ∈ Finset.range (M + 1), q ^ (2 * (k + 1 + r) + 1) * E q (k + 1) r := by
      rw [Finset.sum_range_succ' (fun r => q ^ (2 * (k + r) + 1) * E q k r) (M + 1)]
      have h0 : q ^ (2 * (k + 0) + 1) * E q k 0 = q ^ (2 * k + 1) := by unfold E; simp
      rw [h0, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [E_succ_left]
      have hexp : 2 * (k + (r + 1)) + 1 = 2 * (k + 1 + r) + 1 := by omega
      rw [hexp]
      dsimp [c]
      ring
    have hsum2 : ∑ r ∈ Finset.range (M + 2), E q k r * B q qi (k + r) (M + 1 - r) =
        B q qi k (M + 1) +
          c * ∑ r ∈ Finset.range (M + 1), E q (k + 1) r * B q qi (k + 1 + r) (M - r) := by
      rw [Finset.sum_range_succ' (fun r => E q k r * B q qi (k + r) (M + 1 - r)) (M + 1)]
      have h0 : E q k 0 * B q qi (k + 0) (M + 1 - 0) = B q qi k (M + 1) := by unfold E; simp
      rw [h0, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [E_succ_left, Nat.succ_sub_succ]
      have hk : k + (r + 1) = k + 1 + r := by omega
      rw [hk]
      dsimp [c]
      ring
    rw [hsum1, hsum2]
    linear_combination hrec

private lemma sum_even_q (q : R) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), q ^ (2 * r + 1) * P q (2 * r) =
      ∑ m ∈ Finset.range (2 * n + 2), P q m := by
  induction n with
  | zero =>
    unfold P
    simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 by omega]
    rw [Finset.sum_range_succ _ ((2 * n + 2) + 1), Finset.sum_range_succ _ (2 * n + 2)]
    have hP : P q (2 * n + 2 + 1) = P q (2 * n + 2) * (q ^ (2 * n + 2 + 1) - 1) := by
      unfold P; exact Finset.prod_Icc_succ_top (by omega) _
    rw [hP, show 2 * (n + 1) = 2 * n + 2 by omega]
    ring

end Alg

private lemma X_dvd_q_sub_one : X ∣ (OMA.S_oeis_a207433.q - 1) := by
  refine ⟨1 + X, ?_⟩
  unfold OMA.S_oeis_a207433.q
  ring

private lemma sub_one_dvd_pow_sub_one (f : PowerSeries ℚ) (k : ℕ) : f - 1 ∣ f ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : f ^ (k + 1) - 1 = (f - 1) * f ^ k + (f ^ k - 1) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_right _ _) ih

private lemma X_pow_dvd_prod_Icc (q : PowerSeries ℚ) (hqX : X ∣ q - 1) (g : ℕ → ℕ) (m : ℕ) :
    X ^ m ∣ ∏ j ∈ Finset.Icc 1 m, (q ^ (g j) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), pow_succ]
    exact mul_dvd_mul ih (hqX.trans (sub_one_dvd_pow_sub_one q (g (m + 1))))

private lemma coeff_eq_zero_of_X_pow_dvd {n : ℕ} {f : PowerSeries ℚ} (h : X ^ (n + 1) ∣ f) :
    coeff n f = 0 :=
  (PowerSeries.X_pow_dvd_iff.mp h) n (Nat.lt_succ_self n)

theorem main_proof (n : ℕ) :
    coeff n (∑ m ∈ Finset.range (n + 1),
      OMA.S_oeis_a207433.q⁻¹ ^ (m ^ 2) *
        ∏ k ∈ Finset.Icc 1 m, (OMA.S_oeis_a207433.q ^ (2 * k - 1) - 1)) =
      OMA.S_oeis_a207433.a n := by
  set q := OMA.S_oeis_a207433.q
  have hq0 : constantCoeff q ≠ 0 := by
    unfold q OMA.S_oeis_a207433.q
    simp
  have hinv : q * q⁻¹ = 1 := PowerSeries.mul_inv_cancel q hq0
  have hU_eq : ∑ m ∈ Finset.range (n + 1),
      q⁻¹ ^ (m ^ 2) * ∏ k ∈ Finset.Icc 1 m, (q ^ (2 * k - 1) - 1) = U q q⁻¹ 0 n := by
    unfold U T
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  rw [hU_eq, U_iter q q⁻¹ hinv n 0]
  simp_rw [zero_add, E_zero_eq_P]
  rw [sum_even_q, map_sub]
  have hrem_dvd : X ^ (n + 1) ∣
      ∑ r ∈ Finset.range (n + 1), P q (2 * r) * B q q⁻¹ r (n - r) := by
    refine Finset.dvd_sum fun r hr => ?_
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : X ^ (2 * r) ∣ P q (2 * r) :=
      X_pow_dvd_prod_Icc q X_dvd_q_sub_one (fun j => j) (2 * r)
    have h2 : X ^ (n - r + 1) ∣ B q q⁻¹ r (n - r) := by
      unfold B
      exact dvd_mul_of_dvd_right
        (X_pow_dvd_prod_Icc q X_dvd_q_sub_one (fun j => 2 * r + 2 * j - 1) (n - r + 1)) _
    have h12 : X ^ (2 * r + (n - r + 1)) ∣ P q (2 * r) * B q q⁻¹ r (n - r) := by
      rw [pow_add]
      exact mul_dvd_mul h1 h2
    exact dvd_trans (pow_dvd_pow X (by omega)) h12
  rw [coeff_eq_zero_of_X_pow_dvd hrem_dvd, sub_zero]
  rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, Finset.sum_range_add, map_add]
  have htail_dvd : X ^ (n + 1) ∣ ∑ k ∈ Finset.range (n + 1), P q (n + 1 + k) := by
    refine Finset.dvd_sum fun k _ => ?_
    have hk : X ^ (n + 1 + k) ∣ P q (n + 1 + k) :=
      X_pow_dvd_prod_Icc q X_dvd_q_sub_one (fun j => j) (n + 1 + k)
    exact dvd_trans (pow_dvd_pow X (by omega)) hk
  rw [coeff_eq_zero_of_X_pow_dvd htail_dvd, add_zero]
  rfl

end OMA.A207433Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a207433.main :=
  OMA.A207433Proof.main_proof
