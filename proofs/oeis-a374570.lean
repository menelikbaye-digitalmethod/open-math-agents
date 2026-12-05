import OMAStatements.S_oeis_a374570
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a374570

open OMA.S_oeis_a374570 PowerSeries
open scoped Classical

private noncomputable def psComp2 (F G : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  mk fun n => ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (G ^ k)

private lemma sq_exp (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 (by decide) := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)).symm

private lemma psComp2_X_sq (f : PowerSeries (ZMod 2)) : psComp2 f (X ^ 2) = f ^ 2 := by
  ext n; rw [psComp2, coeff_mk, sq_exp f, coeff_expand]
  simp_rw [← pow_mul, coeff_X_pow]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, Finset.sum_eq_single (n / 2)]
    · rw [if_pos (by omega), mul_one]
    · intro k _ hne; rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg h2]; exact Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega), mul_zero]

private lemma psComp2_inj {F G H : PowerSeries (ZMod 2)} (hF1 : coeff 1 F = 1)
    (hG0 : coeff 0 G = 0) (hH0 : coeff 0 H = 0) (heq : psComp2 F G = psComp2 F H) : G = H := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · exact hG0.trans hH0.symm
    · have hpow : ∀ k j, j < m + 1 → coeff j (G ^ k) = coeff j (H ^ k) := fun k => by
        induction k with
        | zero => intros; rfl
        | succ k ihk =>
          intro j hj; simp only [pow_succ, coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have := Finset.mem_antidiagonal.mp hp; rw [ihk _ (by omega), ih _ (by omega)]
      have hpow2 : ∀ k, coeff (m + 1) (G ^ (k + 2)) = coeff (m + 1) (H ^ (k + 2)) := fun k => by
        rw [pow_succ G (k + 1), pow_succ H (k + 1), coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, coeff_zero_eq_constantCoeff, map_pow, map_pow,
            ← coeff_zero_eq_constantCoeff, hG0, hH0,
            zero_pow (by omega), zero_mul, zero_mul]
        · by_cases hp2 : p.2 = 0
          · rw [hp2, hG0, hH0, mul_zero, mul_zero]
          · rw [hpow (k + 1) p.1 (by omega), ih p.2 (by omega)]
      have hc := congrArg (coeff (m + 1)) heq
      simp only [psComp2, coeff_mk] at hc
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at hc
      simp only [pow_zero, pow_one, hF1, one_mul, Nat.zero_add] at hc
      have htail : ∑ k ∈ Finset.range m, coeff (k + 1 + 1) F * coeff (m + 1) (G ^ (k + 1 + 1)) =
          ∑ k ∈ Finset.range m, coeff (k + 1 + 1) F * coeff (m + 1) (H ^ (k + 1 + 1)) :=
        Finset.sum_congr rfl fun k _ => by rw [show k + 1 + 1 = k + 2 by omega, hpow2 k]
      rw [htail] at hc
      exact add_left_cancel (add_right_cancel hc)

theorem main_proof : type_of% @OMA.S_oeis_a374570.main := by
  intro A ⟨hA0, hA1, C, hC, heq⟩ n hn
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  let A2 := φ A; let C2 := φ C
  have hXφ : φ X = X := map_X _
  have h2z : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]
  have hC2eq : C2 = X + C2 ^ 2 := by have h := congrArg φ hC.2; simpa [C2, hXφ] using h
  have hA2eq : A2 ^ 2 = psComp2 A2 (A2 * C2) := by
    have hmap : φ (psComp A (A * C)) = psComp2 A2 (A2 * C2) := by
      ext k; simp only [φ, A2, C2, psComp, psComp2, coeff_map, coeff_mk, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; congr 1; rw [← map_mul, ← map_pow, coeff_map]
    have h := congrArg φ heq; rwa [map_pow, hmap] at h
  have hAC : A2 * C2 = X ^ 2 := psComp2_inj (by simp [A2, φ, hA1])
    (by rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff]; simp [A2, φ, hA0])
    (by rw [coeff_X_pow]; simp) (hA2eq.symm.trans (psComp2_X_sq A2).symm)
  have hA2 : A2 = X + X * C2 := by
    have hmul : X * A2 = X * (X + X * C2) := by
      have hCX : C2 * (1 + C2) = X := by linear_combination hC2eq + C2 ^ 2 * h2z
      calc X * A2 = A2 * C2 * (1 + C2) := by rw [← hCX]; ring
        _ = X ^ 2 * (1 + C2) := by rw [hAC]
        _ = X * (X + X * C2) := by ring
    ext m; have := congrArg (coeff (m + 1)) hmul; simpa [coeff_succ_X_mul] using this
  have hC2_char : ∀ m, coeff m C2 = if ∃ k : ℕ, m = 2 ^ k then 1 else 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | r
      · rw [show coeff 0 C2 = 0 by simp [C2, φ, hC.1], if_neg]
        rintro ⟨k, hk⟩; have := Nat.one_le_pow k 2 (by decide); omega
      · rw [hC2eq, map_add, coeff_X, if_pos rfl, sq_exp, coeff_expand_of_not_dvd (h := by decide),
          add_zero, if_pos ⟨0, rfl⟩]
      · rw [hC2eq, map_add, coeff_X, if_neg (by omega), zero_add, sq_exp, coeff_expand]
        by_cases h2 : 2 ∣ r + 2
        · rw [if_pos h2, ih ((r + 2) / 2) (by omega)]
          have hiff : (∃ k, (r + 2) / 2 = 2 ^ k) ↔ ∃ k, r + 2 = 2 ^ k := by
            refine ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [pow_succ']; omega⟩, fun ⟨k, hk⟩ => ?_⟩
            rcases k with _ | k
            · omega
            · rw [pow_succ'] at hk; exact ⟨k, by omega⟩
          simp only [hiff]
        · rw [if_neg h2, if_neg]; rintro ⟨k, hk⟩
          rcases k with _ | k
          · omega
          · rw [pow_succ'] at hk; omega
  have hc := congrArg (coeff n) hA2
  rw [show n = (n - 1) + 1 by omega, map_add, coeff_X, if_neg (by omega), zero_add, coeff_succ_X_mul,
    hC2_char (n - 1)] at hc
  simp only [A2, φ, coeff_map, Int.coe_castRingHom] at hc
  rw [← Int.odd_iff, ← ZMod.intCast_eq_one_iff_odd, show n = (n - 1) + 1 by omega, hc]
  have hiff : (∃ k, n - 1 = 2 ^ k) ↔ ∃ k, n - 1 + 1 = 2 ^ k + 1 := by
    refine ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩
  split_ifs with h <;> simp [hiff.mpr, h]

end OMA.P_oeis_a374570

theorem OMA.solution : type_of% @OMA.S_oeis_a374570.main := OMA.P_oeis_a374570.main_proof
