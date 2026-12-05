import OMAStatements.S_oeis_a397348
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries
open scoped Classical

namespace OMA.P_oeis_a397348

private abbrev isPow2 (m : ℕ) : Prop := ∃ k : ℕ, m = 2 ^ k

private lemma not_pow2_odd {m : ℕ} (hm : 1 < m) (hodd : m % 2 = 1) : ¬ isPow2 m := by
  rintro ⟨k, rfl⟩; rcases k with _ | k
  · omega
  · rw [pow_succ'] at hodd; omega

private def bSeq (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * a (n + 1) + ∑ k : Fin n, (3 * ((k.1 + 2 : ℕ) : ℤ) ^ 2 - 1) * bSeq a (k.1 + 2) * a (n - k.1)

private theorem prove_main : type_of% @OMA.S_oeis_a397348.main := by
  intro a hEq
  set A : PowerSeries ℚ := mk fun n => (a n : ℚ)
  set F : PowerSeries ℚ := mk fun n => if n = 0 then 0 else if n = 1 then 1 else ((3 * (n : ℚ) ^ 2 - 1) / (3 * (n : ℚ) ^ 2)) * (a n : ℚ)
  have hF0 : constantCoeff F = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp [F]
  have hSub : HasSubst F := HasSubst.of_constantCoeff_zero hF0
  have ha0 : a 0 = 1 := by
    have hc := congrArg (coeff 0) hEq
    rw [coeff_subst' hSub, finsum_eq_single _ 0 (fun d hd => by rw [coeff_zero_eq_constantCoeff, map_pow, hF0, zero_pow hd, smul_zero])] at hc
    simp only [A, coeff_mk, pow_zero, coeff_one, ↓reduceIte, coeff_zero_eq_constantCoeff, constantCoeff_exp, smul_eq_mul, mul_one] at hc
    exact_mod_cast hc
  have hderiv : derivative ℚ A = A * derivative ℚ F := by
    conv_lhs => rw [hEq]
    rw [derivative_subst hSub, derivative_exp, ← hEq]
  have ha1 : a 1 = 1 := by
    have hc := congrArg (coeff 0) hderiv
    rw [coeff_derivative, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_derivative] at hc
    simp only [A, F, coeff_mk, ha0] at hc; norm_num at hc; exact_mod_cast hc
  have ha_eq : ∀ n : ℕ, 1 ≤ n → a n = (n : ℤ) * bSeq a n := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; rcases n with _ | _ | r
      · omega
      · simp [bSeq, ha1]
      · have hc := congrArg (coeff (r + 1)) hderiv
        rw [coeff_derivative, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x A * coeff y (derivative ℚ F))] at hc
        have hfl : ∑ j ∈ Finset.range (r + 2), coeff j A * coeff (r + 1 - j) (derivative ℚ F) =
            ∑ j ∈ Finset.range (r + 2), coeff (r + 1 - j) A * coeff j (derivative ℚ F) := by
          rw [← Finset.sum_range_reflect (fun j => coeff (r + 1 - j) A * coeff j (derivative ℚ F)) (r + 2)]
          refine Finset.sum_congr rfl fun j hj => by
            have := Finset.mem_range.mp hj
            rw [show r + 2 - 1 - j = r + 1 - j by omega, show r + 1 - (r + 1 - j) = j by omega]
        rw [hfl, Finset.sum_range_succ, Finset.sum_range_succ'] at hc
        simp only [A, coeff_mk, Nat.sub_self, Nat.sub_zero, ha0, Int.cast_one, one_mul, coeff_derivative,
          F, Nat.zero_add, show r + 1 + 1 ≠ 0 by omega, show r + 1 + 1 ≠ 1 by omega, ↓reduceIte] at hc
        have h1t : (if (1 : ℕ) = 0 then (0 : ℚ) else 1) * (((0 : ℕ) : ℚ) + 1) = 1 := by norm_num
        rw [h1t, mul_one] at hc
        have hmid : ∑ j ∈ Finset.range r, (a (r + 1 - (j + 1)) : ℚ) *
            ((if j + 1 + 1 = 0 then (0 : ℚ) else if j + 1 + 1 = 1 then 1 else
              (3 * ((j + 1 + 1 : ℕ) : ℚ) ^ 2 - 1) / (3 * ((j + 1 + 1 : ℕ) : ℚ) ^ 2) * (a (j + 1 + 1) : ℚ)) * (((j + 1 : ℕ) : ℚ) + 1)) =
            (1 / 3 : ℚ) * ((∑ k : Fin r, (3 * ((k.1 + 2 : ℕ) : ℤ) ^ 2 - 1) * bSeq a (k.1 + 2) * a (r - k.1) : ℤ) : ℚ) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (3 * ((k + 2 : ℕ) : ℤ) ^ 2 - 1) * bSeq a (k + 2) * a (r - k))]
          push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
          have hihQ : (a (j + 2) : ℚ) = ((j + 2 : ℕ) : ℚ) * (bSeq a (j + 2) : ℚ) := by
            exact_mod_cast ih (j + 2) (by have := Finset.mem_range.mp hj; omega) (by omega)
          rw [hihQ]
          have hne : ((j : ℚ) + 2) ≠ 0 := by positivity
          push_cast; rw [show (j : ℚ) + 1 + 1 = (j : ℚ) + 2 by ring]; field_simp [hne]
        rw [hmid, show r + 1 + 1 = r + 2 by omega, show ((r + 1 : ℕ) : ℚ) + 1 = ((r + 2 : ℕ) : ℚ) by push_cast; ring] at hc
        have hnr : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hstep : (a (r + 2) : ℚ) * (1 / (3 * ((r + 2 : ℕ) : ℚ))) = (1 / 3 : ℚ) * (bSeq a (r + 2) : ℚ) := by
          conv_rhs => unfold bSeq
          have hdiff : (a (r + 2) : ℚ) * ((r + 2 : ℕ) : ℚ) -
              (3 * ((r + 2 : ℕ) : ℚ) ^ 2 - 1) / (3 * ((r + 2 : ℕ) : ℚ) ^ 2) * (a (r + 2) : ℚ) * ((r + 2 : ℕ) : ℚ) =
              (a (r + 2) : ℚ) * (1 / (3 * ((r + 2 : ℕ) : ℚ))) := by field_simp [hnr]; ring
          push_cast at hc hdiff ⊢; linarith
        have haQ : (a (r + 2) : ℚ) = ((r + 2 : ℕ) : ℚ) * (bSeq a (r + 2) : ℚ) := by
          have := congrArg (· * (3 * ((r + 2 : ℕ) : ℚ))) hstep
          rw [show (a (r + 2) : ℚ) * (1 / (3 * ((r + 2 : ℕ) : ℚ))) * (3 * ((r + 2 : ℕ) : ℚ)) = (a (r + 2) : ℚ) by field_simp [hnr]] at this
          linarith
        exact_mod_cast haQ
  have hpow2_sum : ∀ r : ℕ, (∑ k : Fin r, if isPow2 (k.1 + 2) ∧ isPow2 (r + 1 - k.1) then (1 : ZMod 2) else 0) =
      if isPow2 (r + 3) then 1 else 0 := fun r => by
    let P : PowerSeries (ZMod 2) := mk fun k => if 2 ≤ k ∧ isPow2 k then 1 else 0
    have hsq : P ^ 2 = P.expand 2 (by decide) := by
      simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := P) 2 (by decide)).symm
    have hc := congrArg (coeff (r + 3)) hsq
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x P * coeff y P), coeff_expand] at hc
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ'] at hc
    simp only [P, coeff_mk, show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, false_and, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, show r + 3 - (r + 3) = 0 by omega, show r + 3 - (r + 2) = 1 by omega] at hc
    rw [← Fin.sum_univ_eq_sum_range] at hc
    have hL : ∑ k : Fin r, (if 2 ≤ k.1 + 2 ∧ isPow2 (k.1 + 2) then (1 : ZMod 2) else 0) *
        (if 2 ≤ r + 3 - (k.1 + 2) ∧ isPow2 (r + 3 - (k.1 + 2)) then 1 else 0) =
        ∑ k : Fin r, if isPow2 (k.1 + 2) ∧ isPow2 (r + 1 - k.1) then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun k _ => by
        have := k.isLt; simp only [show 2 ≤ k.1 + 2 by omega, show r + 3 - (k.1 + 2) = r + 1 - k.1 by omega,
          show 2 ≤ r + 1 - k.1 by omega, true_and]; split_ifs <;> simp_all
    rw [show ∑ x : Fin r, (if 2 ≤ x.1 + 1 + 1 ∧ isPow2 (x.1 + 1 + 1) then (1 : ZMod 2) else 0) *
      (if 2 ≤ r + 3 - (x.1 + 1 + 1) ∧ isPow2 (r + 3 - (x.1 + 1 + 1)) then 1 else 0) = _ from hL] at hc
    rw [hc]
    by_cases h2 : 2 ∣ r + 3
    · rw [if_pos h2]
      have hiff : (2 ≤ (r + 3) / 2 ∧ isPow2 ((r + 3) / 2)) ↔ isPow2 (r + 3) := by
        refine ⟨fun ⟨_, m, hm⟩ => ⟨m + 1, by rw [pow_succ']; omega⟩, fun ⟨m, hm⟩ => ?_⟩
        rcases m with _ | _ | m'
        · omega
        · omega
        · rw [pow_succ'] at hm; exact ⟨by omega, m' + 1, by omega⟩
      simp only [hiff]
    · rw [if_neg h2, if_neg]; exact not_pow2_odd (by omega) (by omega)
  have hmod2 : ∀ n : ℕ, 1 ≤ n →
      ((bSeq a n : ℤ) : ZMod 2) = (if isPow2 n ∨ isPow2 (n + 1) then 1 else 0) ∧
      ((a n : ℤ) : ZMod 2) = (if isPow2 (n + 1) then 1 else 0) := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; rcases n with _ | _ | r
      · omega
      · simp [bSeq, ha1, show isPow2 1 from ⟨0, rfl⟩, show isPow2 2 from ⟨1, rfl⟩]
      · have h3 : (3 : ZMod 2) = 1 := by decide
        have hbN : ((bSeq a (r + 2) : ℤ) : ZMod 2) = if isPow2 (r + 2) ∨ isPow2 (r + 3) then 1 else 0 := by
          conv_lhs => unfold bSeq
          push_cast; rw [(ih (r + 1) (by omega) (by omega)).2]
          have hsum : (∑ k : Fin r, (3 * ((k.1 : ZMod 2) + 2) ^ 2 - 1) * ((bSeq a (k.1 + 2) : ℤ) : ZMod 2) *
              ((a (r - k.1) : ℤ) : ZMod 2)) = ∑ k : Fin r, if isPow2 (k.1 + 2) ∧ isPow2 (r + 1 - k.1) then (1 : ZMod 2) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have := k.isLt
            rw [h3, one_mul, (ih (k.1 + 2) (by omega) (by omega)).1, (ih (r - k.1) (by omega) (by omega)).2,
              show r - k.1 + 1 = r + 1 - k.1 by omega]
            by_cases hk2 : k.1 % 2 = 0
            · have hkZ : (k.1 : ZMod 2) + 2 = 0 := by rw [← ZMod.natCast_mod k.1 2, hk2]; decide
              rw [hkZ, show (0 : ZMod 2) ^ 2 - 1 = 1 by decide, one_mul]
              simp only [not_pow2_odd (by omega : 1 < k.1 + 2 + 1) (by omega), or_false]
              split_ifs <;> simp_all
            · have hkZ : (k.1 : ZMod 2) + 2 = 1 := by rw [← ZMod.natCast_mod k.1 2, show k.1 % 2 = 1 by omega]; decide
              rw [hkZ, show (1 : ZMod 2) ^ 2 - 1 = 0 by decide, zero_mul, zero_mul]
              simp [not_pow2_odd (by omega : 1 < k.1 + 2) (by omega)]
          rw [hsum, h3, one_mul, hpow2_sum r]
          have hdisj : ¬ (isPow2 (r + 2) ∧ isPow2 (r + 3)) := fun ⟨h1, h2⟩ =>
            if h : (r + 2) % 2 = 0 then not_pow2_odd (by omega) (by omega) h2 else not_pow2_odd (by omega) (by omega) h1
          by_cases h1 : isPow2 (r + 2)
          · simp [h1, show ¬ isPow2 (r + 3) from fun h2 => hdisj ⟨h1, h2⟩]
          · by_cases h2 : isPow2 (r + 3) <;> simp [h1, h2]
        refine ⟨hbN, ?_⟩
        rw [ha_eq (r + 2) (by omega)]; push_cast; rw [hbN]
        by_cases hp : (r + 2) % 2 = 0
        · rw [show (r : ZMod 2) + 2 = 0 by rw [← ZMod.natCast_mod r 2, show r % 2 = 0 by omega]; decide,
            zero_mul, if_neg (not_pow2_odd (by omega) (by omega))]
        · rw [show (r : ZMod 2) + 2 = 1 by rw [← ZMod.natCast_mod r 2, show r % 2 = 1 by omega]; decide,
            one_mul]; simp only [not_pow2_odd (by omega : 1 < r + 2) (by omega), false_or]
  intro n
  rcases n with _ | m
  · rw [ha0]; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩
  · rw [← ZMod.intCast_eq_one_iff_odd, (hmod2 (m + 1) (by omega)).2]
    split_ifs with h <;> simp [h]

end OMA.P_oeis_a397348

theorem OMA.solution : type_of% @OMA.S_oeis_a397348.main := OMA.P_oeis_a397348.prove_main
