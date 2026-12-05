import OMAStatements.S_oeis_a268301
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries

namespace OMA.P_oeis_a268301

open OMA.S_oeis_a268301

private lemma zmod4_ps_four : (4 : PowerSeries (ZMod 4)) = 0 := by
  have h : (4 : ZMod 4) = 0 := by decide
  rw [← map_ofNat (PowerSeries.C (R := ZMod 4)), h, map_zero]

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if n % 2 = 0 then coeff (n / 2) f else 0 := by
  have h : PowerSeries.expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      PowerSeries.expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, PowerSeries.coeff_expand]
  simp only [Nat.dvd_iff_mod_eq_zero]

theorem solution : type_of% @OMA.S_oeis_a268301.main := by
  intro B hB0 hEq
  have hBu : IsUnit B := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hB0]; exact isUnit_one)
  have hBinv : B * Ring.inverse B = 1 := Ring.mul_inverse_cancel B hBu
  let φ4 : PowerSeries ℤ →+* PowerSeries (ZMod 4) := map (Int.castRingHom (ZMod 4))
  have hXφ4 : φ4 PowerSeries.X = PowerSeries.X := map_X _
  have hmod4 : ∀ r : ℕ,
      (if r = 0 then (-1 : ZMod 4) else 0) =
      coeff r (1 - 2 * φ4 (Ring.inverse B) - 2 * PowerSeries.X * φ4 B) := by
    intro r
    have h := congrArg (Int.castRingHom (ZMod 4)) (hEq r)
    have hIcc : Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)] at h
    rw [← coeff_map, map_mul, map_prod] at h
    have htail : ∏ n ∈ Finset.Icc 2 (r + 1),
        φ4 ((1 - (4 : PowerSeries ℤ) ^ n * PowerSeries.X ^ n) *
          (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * PowerSeries.X ^ n * B) *
          (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * PowerSeries.X ^ (n - 1) * Ring.inverse B)) = 1 := by
      refine Finset.prod_eq_one fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have h4n : (4 : PowerSeries (ZMod 4)) ^ n = 0 := by
        rw [zmod4_ps_four, zero_pow (by omega)]
      have h2n : (2 : PowerSeries (ZMod 4)) ^ (2 * n - 1) = 0 := by
        have hsub : 2 * n - 1 = 2 + (2 * n - 3) := by omega
        rw [hsub, pow_add, show (2 : PowerSeries (ZMod 4)) ^ 2 = 4 by norm_num, zmod4_ps_four, zero_mul]
      simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, h4n, h2n, zero_mul, sub_zero, mul_one]
    rw [htail, mul_one] at h
    have hn1 : φ4 ((1 - (4 : PowerSeries ℤ) ^ 1 * PowerSeries.X ^ 1) *
        (1 - (2 : PowerSeries ℤ) ^ (2 * 1 - 1) * PowerSeries.X ^ 1 * B) *
        (1 - (2 : PowerSeries ℤ) ^ (2 * 1 - 1) * PowerSeries.X ^ (1 - 1) * Ring.inverse B)) =
        1 - 2 * φ4 (Ring.inverse B) - 2 * PowerSeries.X * φ4 B := by
      simp only [show 2 * 1 - 1 = 1 by rfl, pow_one, Nat.sub_self, pow_zero, mul_one,
                 map_mul, map_sub, map_one, map_ofNat, hXφ4, zmod4_ps_four, zero_mul, sub_zero, one_mul]
      have h4 : (1 - 2 * PowerSeries.X * φ4 B) * (1 - 2 * φ4 (Ring.inverse B)) =
          1 - 2 * φ4 (Ring.inverse B) - 2 * PowerSeries.X * φ4 B +
          4 * (PowerSeries.X * φ4 B * φ4 (Ring.inverse B)) := by ring
      rw [h4, zmod4_ps_four, zero_mul, add_zero]
    rw [hn1] at h
    rw [← h]
    split_ifs <;> simp
  have hps4 : (2 : PowerSeries (ZMod 4)) * (1 - φ4 (Ring.inverse B) - PowerSeries.X * φ4 B) = 0 := by
    ext r
    have h := hmod4 r
    have hlin : (2 : PowerSeries (ZMod 4)) * (1 - φ4 (Ring.inverse B) - PowerSeries.X * φ4 B) =
        1 + (1 - 2 * φ4 (Ring.inverse B) - 2 * PowerSeries.X * φ4 B) := by ring
    rw [hlin, map_add, coeff_one, ← h, map_zero]
    split_ifs <;> decide
  have hmul4 : (2 : PowerSeries (ZMod 4)) * (φ4 B - 1 - PowerSeries.X * φ4 B ^ 2) = 0 := by
    have h1 := congrArg (· * φ4 B) hps4
    rw [zero_mul] at h1
    have hinv4 : φ4 (Ring.inverse B) * φ4 B = 1 := by
      rw [← map_mul, mul_comm, hBinv, map_one]
    have h2 : (2 : PowerSeries (ZMod 4)) * (1 - φ4 (Ring.inverse B) - PowerSeries.X * φ4 B) * φ4 B =
        2 * (φ4 B - φ4 (Ring.inverse B) * φ4 B - PowerSeries.X * φ4 B ^ 2) := by ring
    rw [h2, hinv4] at h1
    exact h1
  let φ2 : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  let b : PowerSeries (ZMod 2) := φ2 B
  have hb_eq : ∀ r : ℕ, coeff r b =
      (if r = 0 then (1 : ZMod 2) else 0) + coeff r (PowerSeries.X * b ^ 2) := by
    intro r
    have h4 := congrArg (coeff r) hmul4
    have hcast : (2 : PowerSeries (ZMod 4)) * (φ4 B - 1 - PowerSeries.X * φ4 B ^ 2) =
        φ4 (2 * (B - 1 - PowerSeries.X * B ^ 2)) := by
      simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, hXφ4]
    rw [hcast, coeff_map, map_zero] at h4
    have hdiv4 : (4 : ℤ) ∣ coeff r (2 * (B - 1 - PowerSeries.X * B ^ 2)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h4
    rw [show (2 : PowerSeries ℤ) * (B - 1 - PowerSeries.X * B ^ 2) =
        PowerSeries.C 2 * (B - 1 - PowerSeries.X * B ^ 2) by simp, coeff_C_mul] at hdiv4
    have hdiv2 : (2 : ℤ) ∣ coeff r (B - 1 - PowerSeries.X * B ^ 2) := by
      rcases hdiv4 with ⟨q, hq⟩; exact ⟨q, by omega⟩
    have h0 : (Int.castRingHom (ZMod 2)) (coeff r (B - 1 - PowerSeries.X * B ^ 2)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdiv2
    simp only [← coeff_map, map_sub, map_mul, map_pow, map_X,
               coeff_one] at h0
    have h2 : ∀ x y z : ZMod 2, x - y - z = 0 → x = y + z := by decide
    by_cases hr : r = 0
    · rw [if_pos hr] at h0 ⊢
      rw [map_one] at h0
      exact h2 _ _ _ h0
    · rw [if_neg hr] at h0 ⊢
      rw [map_zero] at h0
      exact h2 _ _ _ h0
  -- Strong induction: coeff n b = 1 iff ∃ k, n = 2^k - 1
  have hb_char : ∀ n : ℕ, coeff n b = 1 ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have h0 : coeff 0 b = 1 := by
          change (Int.castRingHom (ZMod 2)) (coeff 0 B) = 1
          rw [coeff_zero_eq_constantCoeff, hB0, map_one]
        exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => h0⟩
      | succ m =>
        have h := hb_eq (m + 1)
        rw [if_neg (by omega), zero_add, coeff_succ_X_mul, coeff_sq_zmod2] at h
        rw [h]
        by_cases hev : m % 2 = 0
        · rw [if_pos hev, ih (m / 2) (by omega)]
          constructor
          · rintro ⟨k, hk⟩
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            exact ⟨k + 1, by rw [pow_succ']; omega⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk
            | succ k' =>
              have h1 : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
              rw [pow_succ'] at hk
              exact ⟨k', by omega⟩
        · rw [if_neg hev]
          constructor
          · intro h01; exact absurd h01 (by decide)
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk
            | succ k' =>
              have h1 : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
              rw [pow_succ'] at hk
              omega
  intro n
  rw [← hb_char n]
  constructor
  · rintro ⟨m, hm⟩
    change (Int.castRingHom (ZMod 2)) (coeff n B) = 1
    rw [hm, map_add, map_mul, map_ofNat, map_one, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  · intro h
    rcases Int.even_or_odd (coeff n B) with ⟨m, hm⟩ | hodd
    · exfalso
      change (Int.castRingHom (ZMod 2)) (coeff n B) = 1 at h
      rw [hm, map_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at h
      exact absurd h (by decide)
    · exact hodd

end OMA.P_oeis_a268301

theorem OMA.solution : type_of% @OMA.S_oeis_a268301.main := OMA.P_oeis_a268301.solution
