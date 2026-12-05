import OMAStatements.S_oeis_a243514
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open OMA.S_oeis_a243514

def Z1 (s : WordState) : ℕ := min s.1.val 4

def Z2 (s : WordState) : Prop :=
  s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.1 ∧ (s.1 = 0 ∨ s.2.1 ≠ s.2.2)

instance (s : WordState) : Decidable (Z2 s) :=
  by unfold Z2; infer_instance

def Z3 : ℕ → List ℕ
  | 0 => [0, 1]
  | 1 => [2]
  | 2 => [2, 3]
  | 3 => [3, 3, 4]
  | _ => [4, 4, 4, 4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem Z4 :
    ∀ s : WordState, Z2 s →
      (allowed s).map (fun z => Z1 (advance s z)) = Z3 (Z1 s) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem Z5 :
    ∀ s : WordState, Z2 s → ∀ z : Fin 6, z ∈ allowed s → Z2 (advance s z) := by
  decide

def Z6 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, c => ((Z3 c).map (Z6 k)).sum

theorem Z7 (k : ℕ) (s : WordState) (h : Z2 s) :
    (suffixes s k).length = Z6 k (Z1 s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [suffixes, List.length_flatMap, List.length_map, Z6]
    rw [← Z4 s h, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz =>
      ih _ (Z5 s h z hz))

theorem Z8 (k : ℕ) : Z6 k 4 = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Z6 k 4 + (Z6 k 4 + (Z6 k 4 +
      (Z6 k 4 + 0))) = 4 ^ (k + 1)
    rw [ih, pow_succ]
    omega

theorem Z9 (k : ℕ) : 2 * Z6 k 3 = 4 ^ k + 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 * (Z6 k 3 + (Z6 k 3 + (Z6 k 4 + 0))) =
      4 ^ (k + 1) + 2 ^ (k + 1)
    rw [Z8, pow_succ, pow_succ]
    omega

theorem Z10 (k : ℕ) :
    6 * Z6 k 2 = 2 + 3 * 2 ^ k + 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 6 * (Z6 k 2 + (Z6 k 3 + 0)) =
      2 + 3 * 2 ^ (k + 1) + 4 ^ (k + 1)
    have h := Z9 k
    rw [pow_succ, pow_succ]
    omega

theorem Z11 (n : ℕ) :
    18 * Z6 (n + 1) 0 = 26 + 9 * 2 ^ n + 4 ^ n + 6 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 18 * (Z6 (k + 1) 0 + (Z6 k 2 + 0)) =
      26 + 9 * 2 ^ (k + 1) + 4 ^ (k + 1) + 6 * (k + 1)
    have h := Z10 k
    rw [pow_succ, pow_succ]
    omega

theorem Z12 (n : ℕ) (hn : 1 ≤ n) :
    18 * a n = 26 + 9 * 2 ^ n + 4 ^ n + 6 * n := by
  rw [a, if_neg (by omega), Z7 _ _ (by decide)]
  exact Z11 n

theorem Z13 (n : ℕ) (hn : 1 ≤ n) :
    (a (n + 4) : ℤ) - 8 * a (n + 3) + 21 * a (n + 2) -
      22 * a (n + 1) + 8 * a n = 0 := by
  have h0 := Z12 n hn
  have h1 := Z12 (n + 1) (by omega)
  have h2 := Z12 (n + 2) (by omega)
  have h3 := Z12 (n + 3) (by omega)
  have h4 := Z12 (n + 4) (by omega)
  simp only [pow_succ (2 : ℕ), pow_succ (4 : ℕ)] at h1 h2 h3 h4
  omega

open PowerSeries in
theorem Z14 :
    (1 - X) ^ 2 * (1 - 2 * X) * (1 - 4 * X) *
      PowerSeries.mk (fun n => (a n : ℤ)) =
      X * (3 - 19 * X + 33 * X ^ 2 - 16 * X ^ 3) := by
  have w1 : (1 - X : ℤ⟦X⟧) ^ 2 * (1 - 2 * X) * (1 - 4 * X) =
      1 - C 8 * X ^ 1 + C 21 * X ^ 2 - C 22 * X ^ 3 + C 8 * X ^ 4 := by
    norm_num
    ring
  have w2 : (X : ℤ⟦X⟧) * (3 - 19 * X + 33 * X ^ 2 - 16 * X ^ 3) =
      C 3 * X ^ 1 - C 19 * X ^ 2 + C 33 * X ^ 3 - C 16 * X ^ 4 := by
    norm_num
    ring
  rw [w1, w2]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow]
  by_cases hn : n < 5
  · have h0 : a 0 = 0 := by decide
    have h1 : a 1 = 3 := by decide
    have h2 : a 2 = 5 := by decide
    have h3 : a 3 = 10 := by decide
    have h4 : a 4 = 25 := by decide
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp (disch := omega) only [if_pos, if_neg]
  change (a (k + 4) : ℤ) - 8 * a (k + 3) + 21 * a (k + 2) -
    22 * a (k + 1) + 8 * a k = _
  have hk := Z13 k (by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a243514.main := ⟨Z14, Z12⟩
