import OMAStatements.S_mo_479147
import Mathlib
open OMA.S_mo_479147 PowerSeries
private lemma recH {R : Type*} [CommRing R] (a : ℕ → R) (k n : ℕ) : coeff (n+1) (forestH a k) = coeff n (forestH a (k+1) * forestH a 0) := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [forestH, coeff_mk, forests, List.map_flatMap, Function.comp_def, List.map_map, wt]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def, List.sum_map_mul_left, List.sum_map_mul_right]
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_479147.main := by
  intro R _ a
  dsimp only
  have h (k : ℕ) : forestH a k = C (if k = 0 then 1 else a k) + X * (forestH a (k+1) * forestH a 0) := by
    ext n
    cases n with
    | zero => simp [forestH, forests, wt]
    | succ n => simp [coeff_succ_X_mul, recH, coeff_C]
  have x : treeX a = 1 - X * forestH a 1 := by
    ext n
    cases n with
    | zero => simp [treeX]
    | succ n => simp [treeX, forestH, coeff_succ_X_mul, coeff_one]
  constructor
  · have e := h 0
    simp only [ite_true, map_one, zero_add] at e
    rw [x, sub_mul, one_mul, mul_assoc]
    linear_combination e
  · have aux (n k j : ℕ) : coeff n (forestH a (k+1) * forestH a 0 ^ j) = ∑ i ∈ Finset.range (n+1), a (k+i+1) * coeff (n-i) (forestH a 0 ^ (j+i)) := by
      induction n generalizing k j with
      | zero => simp [forestH, forests, wt, coeff_zero_eq_constantCoeff]
      | succ n ih =>
        rw [h (k+1), add_mul, map_add, coeff_C_mul, mul_assoc, coeff_succ_X_mul, mul_assoc, ← pow_succ', ih, Finset.sum_range_succ' (n := n+1)]
        simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_comm]
    intro n
    cases n with
    | zero => simp [treeX]
    | succ n =>
      have e := aux n 0 0
      simp only [pow_zero, mul_one, zero_add] at e
      rw [x]
      simp [coeff_succ_X_mul, coeff_one, e]
