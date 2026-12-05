import OMAStatements.S_mo_490377
import Mathlib

namespace OMA.MO490377

open Polynomial

private lemma doubleSum_reindex {α : Type*} [AddCommMonoid α] (i : ℕ) (f : ℕ → ℕ → α) :
    ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1), f j k =
      ∑ m ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (i - m + 1), f (m + k) k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit :
        ∑ m ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (i + 1 - m + 1), f (m + k) k =
          (∑ m ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (i - m + 1), f (m + k) k) +
            ∑ m ∈ Finset.range (i + 1), f (i + 1) (i + 1 - m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show i + 1 - m + 1 = (i - m + 1) + 1 by omega, Finset.sum_range_succ,
        show m + (i - m + 1) = i + 1 by omega, show i - m + 1 = i + 1 - m by omega]
    conv_rhs =>
      rw [Finset.sum_range_succ, Nat.sub_self, zero_add, Finset.sum_range_one, add_zero, hsplit,
        add_assoc]
    congr 1
    rw [Finset.sum_range_succ' _ (i + 1)]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => f (i + 1) (k + 1)) (i + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show i + 1 - m = i + 1 - 1 - m + 1 by omega]

private lemma inv_factorial_sum (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1),
      Polynomial.C (1 / ((k.factorial * (r - k).factorial : ℕ) : ℚ)) * Polynomial.X ^ k =
      Polynomial.C (1 / (r.factorial : ℚ)) * (Polynomial.X + 1) ^ r := by
  have hr : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hadd : (Polynomial.X + (1 : Polynomial ℚ)) ^ r =
      ∑ k ∈ Finset.range (r + 1), Polynomial.C ((r.choose k : ℕ) : ℚ) * Polynomial.X ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm, C_eq_natCast]
  rw [hadd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch := Nat.choose_mul_factorial_mul_factorial hk_le
  have hk_nz : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hrk_nz : (((r - k).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hq : ((r.choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) *
      (((r - k).factorial : ℕ) : ℚ) = (r.factorial : ℚ) := by
    exact_mod_cast hch
  push_cast
  field_simp
  linarith

noncomputable def RGen (S : ℕ → ℕ → ℕ) (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1),
    Polynomial.C
      (((S (n + j - k) (j - k) * (n + i).factorial : ℕ) : ℚ) *
        ((-1 : ℚ) ^ (n + j + k)) /
        (((n + j - k).factorial * (i - j).factorial * k.factorial : ℕ) : ℚ)) *
      Polynomial.X ^ k * (Polynomial.X + 1) ^ (j - k)

noncomputable def cGen (S : ℕ → ℕ → ℕ) (n i : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (i + 1),
    (-1 : ℚ) ^ (n + m) * (S (n + m) m : ℚ) * ((n + i).factorial : ℚ) /
      (((n + m).factorial * (i - m).factorial : ℕ) : ℚ)

noncomputable def QGen (c : ℕ → ℕ → ℚ) (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.C (c n i) * (Polynomial.X + 1) ^ i

private lemma RGen_eq (S : ℕ → ℕ → ℕ) (n : ℕ) :
    RGen S n = QGen (cGen S) n := by
  simp only [RGen, QGen]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [doubleSum_reindex]
  simp only [cGen, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hinner :
      ∑ k ∈ Finset.range (i - m + 1),
        Polynomial.C
          (((S (n + (m + k) - k) (m + k - k) * (n + i).factorial : ℕ) : ℚ) *
            ((-1 : ℚ) ^ (n + (m + k) + k)) /
            (((n + (m + k) - k).factorial * (i - (m + k)).factorial * k.factorial : ℕ) : ℚ)) *
          Polynomial.X ^ k * (Polynomial.X + 1) ^ (m + k - k) =
        Polynomial.C
          ((-1 : ℚ) ^ (n + m) * (S (n + m) m : ℚ) * ((n + i).factorial : ℚ) /
            ((n + m).factorial : ℚ)) * (Polynomial.X + 1) ^ m *
          ∑ k ∈ Finset.range (i - m + 1),
            Polynomial.C (1 / ((k.factorial * (i - m - k).factorial : ℕ) : ℚ)) *
              Polynomial.X ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsign : (-1 : ℚ) ^ (n + (m + k) + k) = (-1 : ℚ) ^ (n + m) := by
      rw [show n + (m + k) + k = (n + m) + 2 * k by omega, pow_add, pow_mul]
      norm_num
    have hsub1 : n + (m + k) - k = n + m := by omega
    have hsub2 : m + k - k = m := by omega
    have hsub3 : i - (m + k) = i - m - k := by omega
    rw [hsign, hsub1, hsub2, hsub3]
    simp only [Nat.cast_mul]
    rw [show Polynomial.C
        ((-1 : ℚ) ^ (n + m) * (S (n + m) m : ℚ) * ((n + i).factorial : ℚ) /
          ((n + m).factorial : ℚ)) * (Polynomial.X + 1) ^ m *
        (Polynomial.C (1 / ((k.factorial : ℚ) * ((i - m - k).factorial : ℚ))) *
          Polynomial.X ^ k) =
        (Polynomial.C
          ((-1 : ℚ) ^ (n + m) * (S (n + m) m : ℚ) * ((n + i).factorial : ℚ) /
            ((n + m).factorial : ℚ)) *
          Polynomial.C (1 / ((k.factorial : ℚ) * ((i - m - k).factorial : ℚ)))) *
          Polynomial.X ^ k * (Polynomial.X + 1) ^ m by ring]
    rw [← Polynomial.C_mul]
    congr 3
    ring
  rw [hinner, inv_factorial_sum]
  rw [show Polynomial.C
      ((-1 : ℚ) ^ (n + m) * (S (n + m) m : ℚ) * ((n + i).factorial : ℚ) /
        ((n + m).factorial : ℚ)) * (Polynomial.X + 1) ^ m *
      (Polynomial.C (1 / ((i - m).factorial : ℚ)) * (Polynomial.X + 1) ^ (i - m)) =
      (Polynomial.C
        ((-1 : ℚ) ^ (n + m) * (S (n + m) m : ℚ) * ((n + i).factorial : ℚ) /
          ((n + m).factorial : ℚ)) *
        Polynomial.C (1 / ((i - m).factorial : ℚ))) *
        ((Polynomial.X + 1) ^ m * (Polynomial.X + 1) ^ (i - m)) by ring]
  rw [← Polynomial.C_mul, ← pow_add, show m + (i - m) = i by omega]
  congr 1
  simp only [Nat.cast_mul]
  ring

noncomputable def hExpNeg : PowerSeries ℚ :=
  PowerSeries.mk fun r => (-1 : ℚ) ^ r / (r.factorial : ℚ)

noncomputable def ESer : PowerSeries ℚ := hExpNeg - 1

noncomputable def g₁ : PowerSeries ℚ := PowerSeries.X + ESer

noncomputable def LSer : PowerSeries ℚ :=
  PowerSeries.mk fun r => if r = 0 then 0 else (-1 : ℚ) ^ r / (r : ℚ)

noncomputable def g₂ : PowerSeries ℚ := PowerSeries.X + LSer

private lemma coeff_X_mul' (p : PowerSeries ℚ) (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.X * p) = if 1 ≤ r then PowerSeries.coeff (r - 1) p else 0 := by
  simpa only [pow_one] using PowerSeries.coeff_X_pow_mul' p 1 r

private lemma derivative_hExpNeg : PowerSeries.derivative ℚ hExpNeg = -hExpNeg := by
  ext r
  rw [PowerSeries.coeff_derivative, map_neg]
  simp only [hExpNeg, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
  have hrf : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [pow_succ]
  field_simp

private lemma coeff_ESer_pow (m r : ℕ) :
    PowerSeries.coeff r (((m.factorial : ℚ)⁻¹) • (ESer ^ m)) =
      (-1 : ℚ) ^ r * (Nat.stirlingSecond r m : ℚ) / (r.factorial : ℚ) := by
  induction m generalizing r with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    cases r with
    | zero => simp [Nat.stirlingSecond_zero]
    | succ r => simp [PowerSeries.coeff_one, Nat.stirlingSecond_succ_zero]
  | succ m ih =>
    have hderiv :
        PowerSeries.derivative ℚ ((((m + 1).factorial : ℚ)⁻¹) • (ESer ^ (m + 1))) =
          -(((m + 1 : ℕ) : ℚ) • ((((m + 1).factorial : ℚ)⁻¹) • (ESer ^ (m + 1)))) -
            ((m.factorial : ℚ)⁻¹) • (ESer ^ m) := by
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hmf : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hc1 : (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have hE : PowerSeries.derivative ℚ ESer = -(ESer + 1) := by
        simp only [ESer, map_sub, PowerSeries.derivative_one, derivative_hExpNeg]
        ring
      rw [(PowerSeries.derivative ℚ).map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel, hE,
        show ((m + 1 : ℕ) : PowerSeries ℚ) * ESer ^ m * -(ESer + 1) =
            -(((m + 1 : ℕ) : ℚ) • (ESer ^ (m + 1) + ESer ^ m)) by
          rw [mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
          rw [← smul_neg]
          congr 1
          rw [pow_succ']
          ring,
        smul_neg, smul_smul, hc1, smul_add, neg_add,
        smul_smul, mul_comm ((m + 1 : ℕ) : ℚ), hc1, ← sub_eq_add_neg]
    induction r with
    | zero =>
      have hE0 : PowerSeries.constantCoeff ESer = 0 := by simp [ESer, hExpNeg]
      have h0 : PowerSeries.coeff 0 ((((m + 1).factorial : ℚ)⁻¹) • (ESer ^ (m + 1))) = 0 := by
        rw [map_smul, smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hE0,
          zero_pow (Nat.succ_ne_zero m), mul_zero]
      simp [h0, Nat.stirlingSecond_zero_succ]
    | succ r ihr =>
      have hc := congrArg (PowerSeries.coeff r) hderiv
      simp only [PowerSeries.coeff_derivative, map_sub, map_neg, map_smul, smul_eq_mul,
        ihr, ih r] at hc
      have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
      have hrf : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [Nat.stirlingSecond_succ_succ]
      apply mul_right_cancel₀ hr1
      have hce :
          (((m + 1).factorial : ℚ)⁻¹) * PowerSeries.coeff (r + 1) (ESer ^ (m + 1)) *
              ((r : ℚ) + 1) =
            -(((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ r * (Nat.stirlingSecond r (m + 1) : ℚ) /
                (r.factorial : ℚ))) -
              (-1 : ℚ) ^ r * (Nat.stirlingSecond r m : ℚ) / (r.factorial : ℚ) := by
        push_cast at hc ⊢
        linarith [hc]
      rw [map_smul, smul_eq_mul, hce, Nat.factorial_succ r, pow_succ (-1 : ℚ) r]
      push_cast
      field_simp
      ring

private lemma mul_derivative_LSer :
    (1 + PowerSeries.X) * PowerSeries.derivative ℚ LSer = -1 := by
  ext r
  rw [add_mul, one_mul, map_add, coeff_X_mul', PowerSeries.coeff_derivative]
  cases r with
  | zero =>
    simp [LSer, PowerSeries.coeff_mk]
  | succ r =>
    rw [if_pos (by omega), Nat.add_sub_cancel, PowerSeries.coeff_derivative]
    simp only [LSer, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      map_neg, PowerSeries.coeff_one]
    have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
    have hr2 : (r : ℚ) + 1 + 1 ≠ 0 := by positivity
    rw [neg_zero, pow_succ]
    field_simp
    ring

private lemma coeff_LSer_pow (m r : ℕ) :
    PowerSeries.coeff r (((m.factorial : ℚ)⁻¹) • (LSer ^ m)) =
      (-1 : ℚ) ^ r * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ) := by
  induction m generalizing r with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    cases r with
    | zero => simp [Nat.stirlingFirst_zero]
    | succ r => simp [PowerSeries.coeff_one, Nat.stirlingFirst_succ_zero]
  | succ m ih =>
    have hderiv :
        (1 + PowerSeries.X) *
            PowerSeries.derivative ℚ ((((m + 1).factorial : ℚ)⁻¹) • (LSer ^ (m + 1))) =
          -(((m.factorial : ℚ)⁻¹) • (LSer ^ m)) := by
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hmf : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hc1 : (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      rw [(PowerSeries.derivative ℚ).map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel,
        Algebra.mul_smul_comm,
        show ((m + 1 : ℕ) : PowerSeries ℚ) * LSer ^ m * PowerSeries.derivative ℚ LSer =
          ((m + 1 : ℕ) : ℚ) • (LSer ^ m * PowerSeries.derivative ℚ LSer) by
          rw [mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ],
        Algebra.mul_smul_comm, smul_smul, hc1,
        show (1 + PowerSeries.X) * (LSer ^ m * PowerSeries.derivative ℚ LSer) =
          LSer ^ m * ((1 + PowerSeries.X) * PowerSeries.derivative ℚ LSer) by ring,
        mul_derivative_LSer, mul_neg_one, smul_neg]
    induction r with
    | zero =>
      have hL0 : PowerSeries.constantCoeff LSer = 0 := by simp [LSer]
      have h0 : PowerSeries.coeff 0 ((((m + 1).factorial : ℚ)⁻¹) • (LSer ^ (m + 1))) = 0 := by
        rw [map_smul, smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hL0,
          zero_pow (Nat.succ_ne_zero m), mul_zero]
      simp [h0, Nat.stirlingFirst_zero_succ]
    | succ r ihr =>
      have hc := congrArg (PowerSeries.coeff r) hderiv
      rw [add_mul, one_mul, map_add, coeff_X_mul', PowerSeries.coeff_derivative,
        map_neg, map_smul, smul_eq_mul, ih r] at hc
      have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
      have hrf : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      cases r with
      | zero =>
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero, Nat.cast_zero, zero_add,
          mul_one] at hc
        rw [map_smul, smul_eq_mul, Nat.stirlingFirst_succ_succ, Nat.factorial_succ 0,
          Nat.factorial_zero]
        simp only [zero_mul, zero_add, pow_one, Nat.cast_one, mul_one, div_one] at hc ⊢
        linarith [hc]
      | succ s =>
        rw [if_pos (by omega), Nat.add_sub_cancel, PowerSeries.coeff_derivative,
          ihr] at hc
        rw [Nat.stirlingFirst_succ_succ]
        have hs1 : (s : ℚ) + 1 ≠ 0 := by positivity
        have hs2 : (s : ℚ) + 1 + 1 ≠ 0 := by positivity
        have hsf : ((s.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        apply mul_right_cancel₀ hs2
        have hce :
            (((m + 1).factorial : ℚ)⁻¹) * PowerSeries.coeff (s + 1 + 1) (LSer ^ (m + 1)) *
                ((s : ℚ) + 1 + 1) =
              -((s : ℚ) + 1) * ((-1 : ℚ) ^ (s + 1) * (Nat.stirlingFirst (s + 1) (m + 1) : ℚ) /
                ((s + 1).factorial : ℚ)) -
                ((-1 : ℚ) ^ (s + 1) * (Nat.stirlingFirst (s + 1) m : ℚ) /
                  ((s + 1).factorial : ℚ)) := by
          push_cast at hc ⊢
          linarith [hc]
        rw [map_smul, smul_eq_mul, hce, Nat.factorial_succ (s + 1), Nat.factorial_succ s,
          pow_succ (-1 : ℚ) (s + 1)]
        push_cast
        field_simp
        ring

private lemma cGen_eq_coeff_pow (H : PowerSeries ℚ) (S : ℕ → ℕ → ℕ)
    (hH : ∀ m r, PowerSeries.coeff r ((m.factorial : ℚ)⁻¹ • H ^ m) =
      (-1 : ℚ) ^ r * (S r m : ℚ) / (r.factorial : ℚ)) (n i : ℕ) :
    ((n + i).factorial : ℚ) *
        PowerSeries.coeff (n + i) ((i.factorial : ℚ)⁻¹ • (PowerSeries.X + H) ^ i) =
      cGen S n i := by
  rw [add_comm PowerSeries.X H, add_pow, Finset.smul_sum, map_sum, Finset.mul_sum]
  simp only [cGen]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hi_nz : ((i.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hm_nz : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have him_nz : (((i - m).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - m))
  have hnm_nz : (((n + m).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
  have hch : ((i.choose m : ℕ) : ℚ) * (m.factorial : ℚ) * ((i - m).factorial : ℚ) =
      (i.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
  rw [mul_comm (H ^ m), mul_comm _ ((i.choose m : ℕ) : PowerSeries ℚ),
    show ((i.choose m : ℕ) : PowerSeries ℚ) * (PowerSeries.X ^ (i - m) * H ^ m) =
        ((i.choose m : ℕ) : ℚ) • (PowerSeries.X ^ (i - m) * H ^ m) by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ],
    smul_smul, map_smul, smul_eq_mul,
    PowerSeries.coeff_X_pow_mul', if_pos (by omega : i - m ≤ n + i),
    show n + i - (i - m) = n + m by omega]
  have hHm := hH m (n + m)
  rw [map_smul, smul_eq_mul] at hHm
  have hHm' : PowerSeries.coeff (n + m) (H ^ m) =
      (m.factorial : ℚ) * ((-1 : ℚ) ^ (n + m) * (S (n + m) m : ℚ) / ((n + m).factorial : ℚ)) := by
    field_simp at hHm ⊢
    linarith
  rw [hHm']
  push_cast
  field_simp
  rw [← hch]
  ring

private lemma coeff_pow_eq_zero_of_lt {g : PowerSeries ℚ}
    (hg0 : PowerSeries.coeff 0 g = 0) (hg1 : PowerSeries.coeff 1 g = 0) :
    ∀ i k : ℕ, k < 2 * i → PowerSeries.coeff k (g ^ i) = 0 := by
  intro i
  induction i with
  | zero => intro k hk; omega
  | succ i ih =>
    intro k hk
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := by simpa using hx
    by_cases hx1 : x.1 < 2
    · have : x.1 = 0 ∨ x.1 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0, hg0]
      · simp [h1, hg1]
    · have : x.2 < 2 * i := by omega
      simp [ih x.2 this]

private lemma cGen_zero_and_lt {H : PowerSeries ℚ} {S : ℕ → ℕ → ℕ}
    (hH : ∀ m r, PowerSeries.coeff r ((m.factorial : ℚ)⁻¹ • H ^ m) =
      (-1 : ℚ) ^ r * (S r m : ℚ) / (r.factorial : ℚ))
    (h0 : PowerSeries.coeff 0 (PowerSeries.X + H) = 0)
    (h1 : PowerSeries.coeff 1 (PowerSeries.X + H) = 0)
    (hS0 : ∀ n ≥ 1, S n 0 = 0) :
    (∀ n ≥ 1, cGen S n 0 = 0) ∧ (∀ n i, n < i → cGen S n i = 0) := by
  refine ⟨fun n hn => ?_, fun n i hi => ?_⟩
  · simp [cGen, hS0 n hn]
  · rw [← cGen_eq_coeff_pow H S hH n i, map_smul, smul_eq_mul,
      coeff_pow_eq_zero_of_lt h0 h1 i (n + i) (by omega), mul_zero, mul_zero]

private lemma cGen_S2_succ (n k : ℕ) :
    cGen Nat.stirlingSecond (n + 1) (k + 1) =
      ((n + k + 1 : ℕ) : ℚ) * cGen Nat.stirlingSecond n k -
        ((k + 1 : ℕ) : ℚ) * cGen Nat.stirlingSecond n (k + 1) := by
  have hg1 : PowerSeries.derivative ℚ g₁ = PowerSeries.X - g₁ := by
    simp only [g₁, ESer, map_add, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_X, derivative_hExpNeg]
    ring
  have hpow :
      PowerSeries.derivative ℚ ((((k + 1).factorial : ℚ)⁻¹) • g₁ ^ (k + 1)) =
        PowerSeries.X * ((k.factorial : ℚ)⁻¹ • g₁ ^ k) -
          ((k + 1 : ℕ) : ℚ) • ((((k + 1).factorial : ℚ)⁻¹) • g₁ ^ (k + 1)) := by
    have hm1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hkf : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hc1 : (((k + 1).factorial : ℚ)⁻¹) * ((k + 1 : ℕ) : ℚ) = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]; push_cast; field_simp
    rw [(PowerSeries.derivative ℚ).map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel, hg1,
      show (((k + 1 : ℕ) : PowerSeries ℚ) * g₁ ^ k * (PowerSeries.X - g₁)) =
          ((k + 1 : ℕ) : ℚ) • (PowerSeries.X * g₁ ^ k - g₁ ^ (k + 1)) by
        rw [mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
        congr 1
        rw [pow_succ']
        ring,
      smul_smul, hc1, smul_sub, ← Algebra.mul_smul_comm, smul_smul,
      mul_comm ((k + 1 : ℕ) : ℚ), hc1]
  have hcoeff := congrArg (PowerSeries.coeff (n + k + 1)) hpow
  simp only [PowerSeries.coeff_derivative, map_sub, coeff_X_mul',
    Nat.add_sub_cancel, map_smul, smul_eq_mul] at hcoeff
  rw [← cGen_eq_coeff_pow ESer Nat.stirlingSecond coeff_ESer_pow (n + 1) (k + 1),
    ← cGen_eq_coeff_pow ESer Nat.stirlingSecond coeff_ESer_pow n k,
    ← cGen_eq_coeff_pow ESer Nat.stirlingSecond coeff_ESer_pow n (k + 1)]
  simp only [g₁] at hcoeff
  rw [show n + 1 + (k + 1) = n + k + 1 + 1 by omega,
    show n + (k + 1) = n + k + 1 by omega]
  have hfac : ((n + k + 1 + 1).factorial : ℚ) =
      ((n + k + 1 + 1 : ℕ) : ℚ) * ((n + k + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((n + k + 1).factorial : ℚ) =
      ((n + k + 1 : ℕ) : ℚ) * ((n + k).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hfac]
  have hce :
      (((k + 1).factorial : ℚ)⁻¹) *
          PowerSeries.coeff (n + k + 1 + 1) ((PowerSeries.X + ESer) ^ (k + 1)) *
          ((n + k + 1 + 1 : ℕ) : ℚ) =
        (k.factorial : ℚ)⁻¹ * PowerSeries.coeff (n + k) ((PowerSeries.X + ESer) ^ k) -
          ((k + 1 : ℕ) : ℚ) * (((k + 1).factorial : ℚ)⁻¹ *
            PowerSeries.coeff (n + k + 1) ((PowerSeries.X + ESer) ^ (k + 1))) := by
    push_cast at hcoeff ⊢
    linarith [hcoeff]
  rw [show ((n + k + 1 + 1 : ℕ) : ℚ) * ((n + k + 1).factorial : ℚ) *
      (((k + 1).factorial : ℚ)⁻¹ *
        PowerSeries.coeff (n + k + 1 + 1) ((PowerSeries.X + ESer) ^ (k + 1))) =
      ((n + k + 1).factorial : ℚ) * ((((k + 1).factorial : ℚ)⁻¹) *
        PowerSeries.coeff (n + k + 1 + 1) ((PowerSeries.X + ESer) ^ (k + 1)) *
        ((n + k + 1 + 1 : ℕ) : ℚ)) by ring,
    hce, mul_sub, hfac2]
  push_cast
  ring

private lemma cGen_S1_succ (n k : ℕ) :
    cGen Nat.stirlingFirst (n + 1) (k + 1) =
      ((n + k + 1 : ℕ) : ℚ) * cGen Nat.stirlingFirst n k -
        ((n + (k + 1) : ℕ) : ℚ) * cGen Nat.stirlingFirst n (k + 1) := by
  have hg2 : (1 + PowerSeries.X) * PowerSeries.derivative ℚ g₂ = PowerSeries.X := by
    simp only [g₂, map_add, PowerSeries.derivative_X, mul_add, mul_one, mul_derivative_LSer]
    ring
  have hpow :
      (1 + PowerSeries.X) *
          PowerSeries.derivative ℚ ((((k + 1).factorial : ℚ)⁻¹) • g₂ ^ (k + 1)) =
        PowerSeries.X * ((k.factorial : ℚ)⁻¹ • g₂ ^ k) := by
    have hm1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hkf : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hc1 : (((k + 1).factorial : ℚ)⁻¹) * ((k + 1 : ℕ) : ℚ) = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]; push_cast; field_simp
    rw [(PowerSeries.derivative ℚ).map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel,
      Algebra.mul_smul_comm,
      show ((k + 1 : ℕ) : PowerSeries ℚ) * g₂ ^ k * PowerSeries.derivative ℚ g₂ =
        ((k + 1 : ℕ) : ℚ) • (g₂ ^ k * PowerSeries.derivative ℚ g₂) by
        rw [mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ],
      Algebra.mul_smul_comm, smul_smul, hc1,
      show (1 + PowerSeries.X) * (g₂ ^ k * PowerSeries.derivative ℚ g₂) =
        g₂ ^ k * ((1 + PowerSeries.X) * PowerSeries.derivative ℚ g₂) by ring,
      hg2, mul_comm (g₂ ^ k) PowerSeries.X, ← Algebra.mul_smul_comm]
  have hcoeff := congrArg (PowerSeries.coeff (n + k + 1)) hpow
  rw [add_mul, one_mul, map_add, coeff_X_mul', PowerSeries.coeff_derivative,
    PowerSeries.coeff_derivative, coeff_X_mul',
    if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel] at hcoeff
  rw [← cGen_eq_coeff_pow LSer Nat.stirlingFirst coeff_LSer_pow (n + 1) (k + 1),
    ← cGen_eq_coeff_pow LSer Nat.stirlingFirst coeff_LSer_pow n k,
    ← cGen_eq_coeff_pow LSer Nat.stirlingFirst coeff_LSer_pow n (k + 1)]
  simp only [g₂] at hcoeff
  rw [show n + 1 + (k + 1) = n + k + 1 + 1 by omega,
    show n + (k + 1) = n + k + 1 by omega]
  have hfac : ((n + k + 1 + 1).factorial : ℚ) =
      ((n + k + 1 + 1 : ℕ) : ℚ) * ((n + k + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((n + k + 1).factorial : ℚ) =
      ((n + k + 1 : ℕ) : ℚ) * ((n + k).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hce :
      PowerSeries.coeff (n + k + 1 + 1) (((k + 1).factorial : ℚ)⁻¹ • (PowerSeries.X + LSer) ^ (k + 1)) *
          ((n + k + 1 + 1 : ℕ) : ℚ) =
        PowerSeries.coeff (n + k) ((k.factorial : ℚ)⁻¹ • (PowerSeries.X + LSer) ^ k) -
          PowerSeries.coeff (n + k + 1) (((k + 1).factorial : ℚ)⁻¹ • (PowerSeries.X + LSer) ^ (k + 1)) *
            ((n + k + 1 : ℕ) : ℚ) := by
    push_cast at hcoeff ⊢
    linarith [hcoeff]
  rw [hfac, show ((n + k + 1 + 1 : ℕ) : ℚ) * ((n + k + 1).factorial : ℚ) *
      PowerSeries.coeff (n + k + 1 + 1) (((k + 1).factorial : ℚ)⁻¹ • (PowerSeries.X + LSer) ^ (k + 1)) =
    ((n + k + 1).factorial : ℚ) *
      (PowerSeries.coeff (n + k + 1 + 1) (((k + 1).factorial : ℚ)⁻¹ • (PowerSeries.X + LSer) ^ (k + 1)) *
        ((n + k + 1 + 1 : ℕ) : ℚ)) by ring,
    hce, mul_sub, hfac2]
  push_cast
  ring

private lemma QGen_step (c : ℕ → ℕ → ℚ) (α : ℕ → ℚ)
    (hα0 : α 0 = 0)
    (hc0 : ∀ n ≥ 1, c n 0 = 0)
    (hclt : ∀ n i, n < i → c n i = 0)
    (hcrec : ∀ n k, c (n + 1) (k + 1) =
      ((n + k + 1 : ℕ) : ℚ) * c n k - (α n + ((k + 1 : ℕ) : ℚ)) * c n (k + 1))
    (n : ℕ) :
    QGen c (n + 1) =
      (Polynomial.C (((n + 1 : ℕ) : ℚ)) * (Polynomial.X + 1) - Polynomial.C (α n)) * QGen c n +
        Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative (QGen c n) := by
  set u : Polynomial ℚ := Polynomial.X + 1
  have hQ0 : QGen c (n + 1) = ∑ i ∈ Finset.range (n + 1),
      Polynomial.C (c (n + 1) (i + 1)) * u ^ (i + 1) := by
    rw [QGen, Finset.sum_range_succ' _ (n + 1), hc0 (n + 1) (Nat.succ_pos n), Polynomial.C_0,
      zero_mul, add_zero]
  have hderiv : Polynomial.derivative (QGen c n) =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (c n i * (i : ℚ)) * u ^ (i - 1) := by
    simp only [QGen, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one, add_zero,
      mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.C (c n i) * ((i : Polynomial ℚ) * u ^ (i - 1)) = _
    rw [← C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul]
  have hX : Polynomial.X * u = u ^ 2 - u := by simp only [u]; ring
  have hQ1 :
      Polynomial.X * u * Polynomial.derivative (QGen c n) =
        ∑ i ∈ Finset.range (n + 1), Polynomial.C (c n i * (i : ℚ)) * u ^ (i + 1) -
          ∑ i ∈ Finset.range (n + 1), Polynomial.C (c n i * (i : ℚ)) * u ^ i := by
    rw [hderiv, hX, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.add_sub_cancel]
      ring
  have hQ2 :
      (Polynomial.C (((n + 1 : ℕ) : ℚ)) * u - Polynomial.C (α n)) * QGen c n =
        ∑ i ∈ Finset.range (n + 1), Polynomial.C (((n + 1 : ℕ) : ℚ) * c n i) * u ^ (i + 1) -
          ∑ i ∈ Finset.range (n + 1), Polynomial.C (α n * c n i) * u ^ i := by
    simp only [QGen, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.C_mul]
    ring
  rw [hQ0, hQ2, hQ1]
  have hr1 :
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (c (n + 1) (i + 1)) * u ^ (i + 1) =
        ∑ i ∈ Finset.range (n + 1),
          (Polynomial.C (((n + i + 1 : ℕ) : ℚ) * c n i) * u ^ (i + 1) -
            Polynomial.C ((α n + ((i + 1 : ℕ) : ℚ)) * c n (i + 1)) * u ^ (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcrec n i, Polynomial.C_sub, sub_mul]
  rw [hr1, Finset.sum_sub_distrib]
  have hplus :
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (((n + i + 1 : ℕ) : ℚ) * c n i) * u ^ (i + 1) =
        (∑ i ∈ Finset.range (n + 1), Polynomial.C (((n + 1 : ℕ) : ℚ) * c n i) * u ^ (i + 1)) +
          ∑ i ∈ Finset.range (n + 1), Polynomial.C (c n i * (i : ℚ)) * u ^ (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← Polynomial.C_add]
    congr 2
    push_cast
    ring
  have hshift :
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((α n + ((i + 1 : ℕ) : ℚ)) * c n (i + 1)) * u ^ (i + 1) =
        (∑ i ∈ Finset.range (n + 1), Polynomial.C (α n * c n i) * u ^ i) +
          ∑ i ∈ Finset.range (n + 1), Polynomial.C (c n i * (i : ℚ)) * u ^ i := by
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [← Finset.sum_add_distrib, Finset.sum_range_succ']
    have h0zero : Polynomial.C (α n * c n 0) * u ^ 0 +
        Polynomial.C (c n 0 * ((0 : ℕ) : ℚ)) * u ^ 0 = 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hα0]
      · simp [hc0 n (Nat.pos_of_ne_zero hn)]
    have hnzero :
        Polynomial.C ((α n + ((n + 1 : ℕ) : ℚ)) * c n (n + 1)) * u ^ (n + 1) = 0 := by
      simp [hclt n (n + 1) (Nat.lt_succ_self n)]
    rw [h0zero, add_zero, hnzero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← Polynomial.C_add]
    congr 2
    push_cast
    ring
  rw [hplus, hshift]
  ring

private lemma T1_vanish (n : ℕ) : ∀ k : ℤ, k < 0 ∨ (n : ℤ) < k → OMA.S_mo_490377.T1 n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    simp only [OMA.S_mo_490377.T1, Nat.cast_zero] at hk ⊢
    split_ifs with h0
    · omega
    · rfl
  | succ n ih =>
    intro k hk
    simp only [OMA.S_mo_490377.T1]
    split_ifs with hlt
    · rfl
    · have hk1 : k < 0 ∨ (n : ℤ) < k := by omega
      have hk2 : k - 1 < 0 ∨ (n : ℤ) < k - 1 := by omega
      rw [ih k hk1, ih (k - 1) hk2]
      ring

private lemma T2_vanish (n : ℕ) : ∀ k : ℤ, k < 0 ∨ (n : ℤ) < k → OMA.S_mo_490377.T2 n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    simp only [OMA.S_mo_490377.T2, Nat.cast_zero] at hk ⊢
    split_ifs with h0
    · omega
    · rfl
  | succ n ih =>
    intro k hk
    simp only [OMA.S_mo_490377.T2]
    split_ifs with hlt
    · rfl
    · have hk1 : k < 0 ∨ (n : ℤ) < k := by omega
      have hk2 : k - 1 < 0 ∨ (n : ℤ) < k - 1 := by omega
      rw [ih k hk1, ih (k - 1) hk2]
      ring

noncomputable def PGen (T : ℕ → ℤ → ℤ) (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (T n k : ℚ) * Polynomial.X ^ k

private lemma coeff_PGen (T : ℕ → ℤ → ℤ)
    (hvan : ∀ (n : ℕ) (k : ℤ), k < 0 ∨ (n : ℤ) < k → T n k = 0) (n m : ℕ) :
    (PGen T n).coeff m = (T n m : ℚ) := by
  rw [PGen, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hm : m ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have hmn : (n : ℤ) < (m : ℤ) := by
        rw [Finset.mem_range] at hm
        omega
      simp [hvan n m (Or.inr hmn)]
    · intro k hk
      have hne : m ≠ k := fun h => hm (h ▸ hk)
      simp [hne]

private lemma P1_step (n : ℕ) :
    PGen OMA.S_mo_490377.T1 (n + 1) =
      Polynomial.C (((n + 1 : ℕ) : ℚ)) * (Polynomial.X + 1) * PGen OMA.S_mo_490377.T1 n +
        Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative (PGen OMA.S_mo_490377.T1 n) := by
  ext m
  have hc := coeff_PGen OMA.S_mo_490377.T1 T1_vanish
  rw [hc (n + 1) m]
  rw [show Polynomial.C (((n + 1 : ℕ) : ℚ)) * (Polynomial.X + 1) * PGen OMA.S_mo_490377.T1 n +
        Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative (PGen OMA.S_mo_490377.T1 n) =
      Polynomial.C (((n + 1 : ℕ) : ℚ)) * (Polynomial.X * PGen OMA.S_mo_490377.T1 n +
        PGen OMA.S_mo_490377.T1 n) +
        (Polynomial.X ^ 2 * Polynomial.derivative (PGen OMA.S_mo_490377.T1 n) +
          Polynomial.X * Polynomial.derivative (PGen OMA.S_mo_490377.T1 n)) by ring]
  cases m with
  | zero =>
    simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_pow_mul',
      show ¬(2 ≤ 0) by omega, ↓reduceIte, zero_add, add_zero, OMA.S_mo_490377.T1, Nat.cast_zero,
      lt_self_iff_false, zero_sub, hc n 0, T1_vanish n (-1) (Or.inl (by omega)), mul_zero]
    push_cast
    ring
  | succ m =>
    have hm_sub : (m + 1 : ℤ) - 1 = (m : ℤ) := by omega
    simp only [OMA.S_mo_490377.T1, Nat.cast_add, Nat.cast_one]
    split_ifs with hlt
    · omega
    · cases m with
      | zero =>
        simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul',
          show ¬(2 ≤ 0 + 1) by omega, ↓reduceIte, coeff_derivative, hc n 1, hc n 0,
          Nat.cast_zero, zero_add]
        push_cast
        ring
      | succ k =>
        simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul',
          show (2 ≤ k + 1 + 1) by omega, ↓reduceIte,
          show k + 1 + 1 - 2 = k by omega, coeff_derivative,
          show k + 1 + 1 = k + 2 by omega, hc n (k + 2), hc n (k + 1), hm_sub]
        push_cast
        ring

private lemma P2_step (n : ℕ) :
    PGen OMA.S_mo_490377.T2 (n + 1) =
      (Polynomial.C (((n + 1 : ℕ) : ℚ)) * (Polynomial.X + 1) - Polynomial.C (n : ℚ)) *
          PGen OMA.S_mo_490377.T2 n +
        Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative (PGen OMA.S_mo_490377.T2 n) := by
  ext m
  have hc := coeff_PGen OMA.S_mo_490377.T2 T2_vanish
  rw [hc (n + 1) m]
  rw [show (Polynomial.C (((n + 1 : ℕ) : ℚ)) * (Polynomial.X + 1) - Polynomial.C (n : ℚ)) *
          PGen OMA.S_mo_490377.T2 n +
        Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative (PGen OMA.S_mo_490377.T2 n) =
      Polynomial.C (((n + 1 : ℕ) : ℚ)) * (Polynomial.X * PGen OMA.S_mo_490377.T2 n) +
        PGen OMA.S_mo_490377.T2 n +
        (Polynomial.X ^ 2 * Polynomial.derivative (PGen OMA.S_mo_490377.T2 n) +
          Polynomial.X * Polynomial.derivative (PGen OMA.S_mo_490377.T2 n)) by
    simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
    ring]
  cases m with
  | zero =>
    simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_pow_mul',
      show ¬(2 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero, OMA.S_mo_490377.T2, Nat.cast_zero,
      lt_self_iff_false, zero_add, zero_sub, hc n 0, T2_vanish n (-1) (Or.inl (by omega))]
    ring
  | succ m =>
    have hm_sub : (m + 1 : ℤ) - 1 = (m : ℤ) := by omega
    simp only [OMA.S_mo_490377.T2, Nat.cast_add, Nat.cast_one]
    split_ifs with hlt
    · omega
    · cases m with
      | zero =>
        simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul',
          show ¬(2 ≤ 0 + 1) by omega, ↓reduceIte, coeff_derivative, hc n 1, hc n 0,
          Nat.cast_zero, zero_add]
        push_cast
        ring
      | succ k =>
        simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul',
          show (2 ≤ k + 1 + 1) by omega, ↓reduceIte,
          show k + 1 + 1 - 2 = k by omega, coeff_derivative,
          show k + 1 + 1 = k + 2 by omega, hc n (k + 2), hc n (k + 1), hm_sub]
        push_cast
        ring

theorem main_proof : ∀ n : ℕ,
    OMA.S_mo_490377.R1 n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (OMA.S_mo_490377.T1 n k : ℚ) * Polynomial.X ^ k ∧
    OMA.S_mo_490377.R2 n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (OMA.S_mo_490377.T2 n k : ℚ) * Polynomial.X ^ k := by
  have hg₁_0 : PowerSeries.coeff 0 (PowerSeries.X + ESer) = 0 := by
    simp [ESer, hExpNeg]
  have hg₁_1 : PowerSeries.coeff 1 (PowerSeries.X + ESer) = 0 := by
    simp [ESer, hExpNeg]
  have hg₂_0 : PowerSeries.coeff 0 (PowerSeries.X + LSer) = 0 := by
    simp [LSer]
  have hg₂_1 : PowerSeries.coeff 1 (PowerSeries.X + LSer) = 0 := by
    simp [LSer]
  obtain ⟨hc2_0, hc2_lt⟩ := cGen_zero_and_lt coeff_ESer_pow hg₁_0 hg₁_1
    (fun n hn => by
      cases n with
      | zero => omega
      | succ m => exact Nat.stirlingSecond_succ_zero m)
  obtain ⟨hc1_0, hc1_lt⟩ := cGen_zero_and_lt coeff_LSer_pow hg₂_0 hg₂_1
    (fun n hn => by
      cases n with
      | zero => omega
      | succ m => exact Nat.stirlingFirst_succ_zero m)
  have hQ1 : ∀ n, QGen (cGen Nat.stirlingSecond) n = PGen OMA.S_mo_490377.T1 n := by
    intro n
    induction n with
    | zero =>
      simp [QGen, PGen, cGen, OMA.S_mo_490377.T1, Nat.stirlingSecond_zero]
    | succ n ih =>
      have hQs := QGen_step (cGen Nat.stirlingSecond) (fun _ => 0) rfl hc2_0 hc2_lt
        (fun m k => by simpa [zero_add] using cGen_S2_succ m k) n
      rw [hQs, ih, P1_step]
      simp
  have hQ2 : ∀ n, QGen (cGen Nat.stirlingFirst) n = PGen OMA.S_mo_490377.T2 n := by
    intro n
    induction n with
    | zero =>
      simp [QGen, PGen, cGen, OMA.S_mo_490377.T2, Nat.stirlingFirst_zero]
    | succ n ih =>
      have hQs := QGen_step (cGen Nat.stirlingFirst) (fun m => (m : ℚ)) (by simp) hc1_0 hc1_lt
        (fun m k => by simpa using cGen_S1_succ m k) n
      rw [hQs, ih, P2_step]
  intro n
  exact ⟨by simpa [OMA.S_mo_490377.R1, RGen, PGen] using (RGen_eq Nat.stirlingSecond n).trans (hQ1 n),
    by simpa [OMA.S_mo_490377.R2, RGen, PGen] using (RGen_eq Nat.stirlingFirst n).trans (hQ2 n)⟩

end OMA.MO490377

theorem OMA.solution : type_of% @OMA.S_mo_490377.main :=
  OMA.MO490377.main_proof
