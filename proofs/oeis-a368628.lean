import OMAStatements.S_oeis_a368628
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries
open scoped Classical

namespace OMA.P_oeis_a368628

open OMA.S_oeis_a368628

theorem main_proof : type_of% @OMA.S_oeis_a368628.main := by
  intro A hA n
  let E : PowerSeries ℤ := mk fun k => if k % 2 = 0 then coeff k A else 0
  let O : PowerSeries ℤ := mk fun k => if k % 2 = 1 then coeff k A else 0
  have hEO : A = E + O := by
    ext k; simp only [map_add, E, O, coeff_mk]
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have hneg : negArg A = E - O := by
    ext k; simp only [map_sub, negArg, E, O, coeff_mk]
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_neg (by omega), sub_zero, (Nat.even_iff.mpr h).neg_one_pow, one_mul]
    · rw [if_neg h, if_pos (by omega), zero_sub, (Nat.odd_iff.mpr (by omega)).neg_one_pow]; ring
  have hZ : A = 1 + X * (2 * E * O + E ^ 4 + 6 * E ^ 2 * O ^ 2 + O ^ 4) := by
    have h2 : 2 * A = 2 * (1 + X * (2 * E * O + E ^ 4 + 6 * E ^ 2 * O ^ 2 + O ^ 4)) := by
      unfold IsA368628 at hA
      have hsp : (A ^ 2 - negArg A ^ 2) + (A ^ 4 + negArg A ^ 4) =
          2 * (2 * E * O + E ^ 4 + 6 * E ^ 2 * O ^ 2 + O ^ 4) := by rw [hneg, hEO]; ring
      linear_combination hA + X * hsp
    ext k; have hk := congrArg (coeff k) h2
    change coeff k (C 2 * A) = coeff k (C 2 * _) at hk
    rw [coeff_C_mul, coeff_C_mul] at hk; omega
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  let A2 := φ A
  have hXφ : φ X = X := map_X _
  have h2z : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]
  have hA2 : A2 = 1 + X * A2 ^ 4 := by
    have h := congrArg φ hZ
    have hAEO : φ A = φ E + φ O := by rw [hEO, map_add]
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, hXφ] at h
    dsimp only [A2]; rw [hAEO] at h ⊢
    linear_combination h + X * (φ E * φ O * (1 - 2 * φ E ^ 2 - 2 * φ O ^ 2)) * h2z
  have hsq : ∀ f : PowerSeries (ZMod 2), f ^ 2 = f.expand 2 (by decide) := fun f => by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)).symm
  have hA4 : A2 ^ 4 = (A2.expand 2 (by decide)).expand 2 (by decide) := by
    rw [show A2 ^ 4 = (A2 ^ 2) ^ 2 by ring, hsq, hsq]
  have hstep : ∀ k : ℕ, (4 ^ (k + 1) - 1) / 3 = 4 * ((4 ^ k - 1) / 3) + 1 := fun k => by
    have hd : ∀ m, 3 ∣ 4 ^ m - 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨q, hq⟩ := ih; have := Nat.one_le_pow m 4 (by decide)
        exact ⟨4 * q + 1, by rw [pow_succ']; omega⟩
    have h1 := Nat.mul_div_cancel' (hd k); have h2 := Nat.mul_div_cancel' (hd (k + 1))
    have := Nat.one_le_pow k 4 (by decide); rw [pow_succ'] at h2; omega
  have hchar : ∀ m : ℕ, coeff m A2 = if ∃ k : ℕ, m = (4 ^ k - 1) / 3 then 1 else 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | m
      · rw [hA2, map_add, coeff_zero_X_mul, coeff_one, if_pos rfl, add_zero, if_pos ⟨0, rfl⟩]
      · rw [hA2, map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, hA4, coeff_expand, coeff_expand]
        by_cases h2 : 2 ∣ m
        · rw [if_pos h2]
          by_cases h22 : 2 ∣ m / 2
          · rw [if_pos h22, ih (m / 2 / 2) (by omega)]
            have hiff : (∃ k, m / 2 / 2 = (4 ^ k - 1) / 3) ↔ ∃ k, m + 1 = (4 ^ k - 1) / 3 := by
              refine ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [hstep]; omega⟩, fun ⟨k, hk⟩ => ?_⟩
              rcases k with _ | k
              · simp at hk
              · rw [hstep] at hk; exact ⟨k, by omega⟩
            simp only [hiff]
          · rw [if_neg h22, if_neg]; rintro ⟨k, hk⟩
            rcases k with _ | k
            · simp at hk
            · rw [hstep] at hk; omega
        · rw [if_neg h2, if_neg]; rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk
          · rw [hstep] at hk; omega
  have hc := hchar n
  simp only [A2, φ, coeff_map, Int.coe_castRingHom] at hc
  rw [← Int.odd_iff, ← ZMod.intCast_eq_one_iff_odd, hc]
  split_ifs with h <;> simp [h]

end OMA.P_oeis_a368628

theorem OMA.solution : type_of% @OMA.S_oeis_a368628.main := OMA.P_oeis_a368628.main_proof
