import OMAStatements.S_oeis_a368633
import Mathlib

open OMA.S_oeis_a368633
open PowerSeries

namespace P368633

open Finset

theorem sym (f : ℕ → ZMod 2) (m : ℕ) :
    ∑ p ∈ antidiagonal m, f p.1 * f p.2 = if Even m then f (m / 2) * f (m / 2) else 0 := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero => simp
  | one =>
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => f p.1 * f p.2)]
    simpa [mul_comm (f 1)] using CharTwo.add_self_eq_zero (f 0 * f 1)
  | more n ih _ =>
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun p => f p.1 * f p.2),
        Finset.Nat.sum_antidiagonal_succ' (f := fun p => f (p.1 + 1) * f p.2)]
    simp only [mul_comm (f (n + 1 + 1)) (f 0), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
    rw [ih (fun j => f (j+1))]
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    have he : Even (n + 2) ↔ Even n := by simp [Nat.even_iff]
    simp [hdiv, he]

theorem coeff_rel (A : PowerSeries ℤ) (h : IsGF A) (n : ℕ) :
    coeff (n + 1) A = (2 - (-1) ^ n) * ∑ p ∈ antidiagonal n, coeff p.1 A * coeff p.2 A := by
  conv_lhs => rw [h]
  rw [← map_pow, map_sub, map_add, mul_assoc, coeff_succ_X_mul, coeff_rescale,
    show (2 : PowerSeries ℤ) = C (2 : ℤ) by simp, coeff_C_mul, coeff_succ_X_mul, pow_two, coeff_mul]
  simp
  ring

theorem coeff_zero_eq (A : PowerSeries ℤ) (h : IsGF A) : coeff 0 A = 1 := by
  conv_lhs => rw [h]
  simp [mul_assoc]

theorem parity (A : PowerSeries ℤ) (h : IsGF A) :
    ∀ n, Odd (coeff n A) ↔ ∃ k, n + 1 = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by rw [coeff_zero_eq A h]; decide⟩
    | succ n =>
      rw [coeff_rel A h n]
      have hodd : Odd ((2 : ℤ) - (-1) ^ n) := by
        rcases neg_one_pow_eq_or ℤ n with h1 | h1 <;> rw [h1] <;> decide
      rw [Int.odd_mul, and_iff_right hodd, ← ZMod.intCast_eq_one_iff_odd]
      push_cast
      rw [sym (fun i => ((coeff i A : ℤ) : ZMod 2)) n]
      split_ifs with he
      · obtain ⟨m, rfl⟩ := he
        have hm : (m + m) / 2 = m := by omega
        rw [hm, ← Int.cast_mul, ZMod.intCast_eq_one_iff_odd, Int.odd_mul, and_self,
          ih m (by omega)]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
      · simp only [zero_ne_one, false_iff]
        rintro ⟨k, hk⟩
        apply he
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨2 ^ k - 1, by rw [pow_succ] at hk; have := Nat.one_le_two_pow (n := k); omega⟩

def b : ℕ → ℤ
  | 0 => 1
  | n + 1 => (2 - (-1) ^ n) * ∑ i : Fin (n + 1), b i * b (n - i)
decreasing_by all_goals (have := i.isLt; omega)

theorem exists_gf : ∃ A, IsGF A := by
  refine ⟨mk b, ?_⟩
  unfold IsGF
  ext n
  cases n with
  | zero => simp [mul_assoc, b]
  | succ n =>
    rw [← map_pow, map_sub, map_add, mul_assoc, coeff_succ_X_mul, coeff_rescale,
      show (2 : PowerSeries ℤ) = C (2 : ℤ) by simp, coeff_C_mul, coeff_succ_X_mul, pow_two,
      coeff_mul]
    simp only [coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, zero_add]
    rw [b, Fin.sum_univ_eq_sum_range (fun i => b i * b (n - i)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    ring

end P368633

theorem OMA.solution : type_of% @OMA.S_oeis_a368633.main := by
  refine ⟨P368633.exists_gf, fun A h n => ?_⟩
  rw [P368633.parity A h n]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by have := Nat.one_le_two_pow (n := k); omega⟩
