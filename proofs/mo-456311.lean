import OMAStatements.S_mo_456311
import Mathlib

namespace OMA.P_mo_456311

open Polynomial OMA.S_mo_456311

theorem prod_range_sub (j : ℕ) : ∏ m ∈ Finset.range j, ((j : ℚ) - m) = (j.factorial : ℚ) := by
  have h1 : ∏ m ∈ Finset.range j, ((j : ℚ) - m) =
      ∏ m ∈ Finset.range j, (((j - 1 - m : ℕ) : ℚ) + 1) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  refine h1.trans ((Finset.prod_range_reflect (fun m : ℕ => ((m : ℚ) + 1)) j).trans ?_)
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
  push_cast
  rfl

theorem prod_erase (j k : ℕ) :
    ∏ m ∈ (Finset.range (j + k + 1)).erase j, ((j : ℚ) - m) =
      (-1) ^ k * (j.factorial : ℚ) * (k.factorial : ℚ) := by
  induction k with
  | zero =>
    rw [add_zero, Finset.range_add_one, Finset.erase_insert (by simp), prod_range_sub]
    simp
  | succ k ih =>
    rw [show j + (k + 1) + 1 = (j + k + 1) + 1 by ring, Finset.range_add_one,
      Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem eval_L (n j a : ℕ) (hj : j ≤ n) (ha : a ≤ n) :
    (∏ m ∈ (Finset.range (n + 1)).erase j, (X - C (m : ℚ))).eval (a : ℚ) =
      if a = j then (-1) ^ (n - j) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) else 0 := by
  rw [eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  split_ifs with h
  · subst h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [prod_erase, show a + k - a = k by omega]
  · exact Finset.prod_eq_zero (i := a)
      (Finset.mem_erase.mpr ⟨h, Finset.mem_range.mpr (by omega)⟩) (by simp)

theorem natDeg_L (n j : ℕ) (hj : j < n + 1) :
    (∏ m ∈ (Finset.range (n + 1)).erase j, (X - C (m : ℚ))).natDegree < n + 1 := by
  refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range]
  omega

noncomputable def N (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j =>
    (-1 : ℚ) ^ (n - (j : ℕ)) / (((j : ℕ).factorial : ℚ) * ((n - (j : ℕ)).factorial : ℚ)) *
      (∏ m ∈ (Finset.range (n + 1)).erase (j : ℕ), (X - C (m : ℚ))).coeff (i : ℕ)

theorem mul_N (n : ℕ) : M n * N n = 1 := by
  ext a j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [M, N, Matrix.of_apply]
  have key : ∀ (c : ℚ) (L : ℚ[X]), L.natDegree < n + 1 →
      ∑ i : Fin (n + 1), (((a : ℕ) : ℚ) ^ (i : ℕ) * (c * L.coeff (i : ℕ))) =
        c * L.eval ((a : ℕ) : ℚ) := by
    intro c L hL
    rw [eval_eq_sum_range' hL, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key _ _ (natDeg_L n j j.is_lt), eval_L n j a (by omega) (by omega)]
  by_cases h : a = j
  · subst h
    simp only [if_true]
    have h1 : (((a : ℕ).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : (((n - (a : ℕ)).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  · have h' : (a : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
    simp [h, h']

end OMA.P_mo_456311

theorem OMA.solution : type_of% @OMA.S_mo_456311.main := by
  intro n i j
  rw [Matrix.inv_eq_right_inv (OMA.P_mo_456311.mul_N n)]
  rfl
