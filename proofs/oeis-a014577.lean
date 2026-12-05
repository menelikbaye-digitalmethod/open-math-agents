import OMAStatements.S_oeis_a014577
import Mathlib

/-!
# A014577: the step directions of the Heighway dragon obey the conjectured row recursion

`dir k = -∏_{j<k} t j`, where the turn `t j` is `-i` if `a j = 1` and `i` otherwise.
* Shift law (`shift`): for `n ≥ 1` and `j + 1 < 2^n`, `a (2^n + j) = a j`, except at
  `j = 2^(n-1) - 1`, where the bit flips. The proof is by induction on `n`: for even `j` both sides
  read `j mod 4` (since `4 ∣ 2^n` once `n ≥ 2`); for odd `j` both sides halve.
* Hence `∏_{j<i} t (2^n + j) = ± ∏_{j<i} t j`, with sign `-1` exactly when `2^(n-1) ≤ i`.
* `dir (2^n) = 1` for `n ≥ 1`, which gives `dir (2^n + i) = -dir i` for `i < 2^(n-1)` and
  `dir (2^n + i) = dir i` for `2^(n-1) ≤ i < 2^n`. That is the row recursion, and rows `0`–`4`
  follow from it.
-/

namespace OMA.P014577

open OMA.S_oeis_a014577 Finset

lemma a_eq (n : ℕ) : a n = if n % 4 = 0 then 1 else if n % 4 = 2 then 0 else a (n / 2) := by
  rw [a]

lemma a_le_one : ∀ n, a n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [a_eq]
    split_ifs with h1 h2
    · exact le_rfl
    · exact zero_le_one
    · exact ih _ (by omega)

lemma a_pow_sub_one (m : ℕ) : a (2 ^ m - 1) = 1 := by
  induction m with
  | zero => rw [a_eq]; simp
  | succ m ih =>
    have h2 : 0 < 2 ^ m := by positivity
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [a_eq]
    have e1 : (2 ^ (m + 1) - 1) % 4 ≠ 0 := by omega
    have e2 : (2 ^ (m + 1) - 1) % 4 ≠ 2 := by omega
    rw [if_neg e1, if_neg e2, show (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 by omega]
    exact ih

lemma shift (n : ℕ) (hn : 1 ≤ n) : ∀ j, j + 1 < 2 ^ n →
    a (2 ^ n + j) = if j + 1 = 2 ^ (n - 1) then 1 - a j else a j := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro j hj
    obtain rfl : j = 0 := by norm_num at hj; omega
    norm_num
    rw [a_eq 2, a_eq 0]
    norm_num
  | succ n hn ih =>
    intro j hj
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    simp only [Nat.add_sub_cancel]
    rcases (show j % 4 = 0 ∨ j % 4 = 2 ∨ j % 2 = 1 by omega) with h | h | h
    · have hne : ¬ j + 1 = 2 ^ n := by omega
      have hm : (2 ^ (n + 1) + j) % 4 = 0 := by omega
      rw [if_neg hne, a_eq (2 ^ (n + 1) + j), a_eq j, if_pos hm, if_pos h]
    · have hne : ¬ j + 1 = 2 ^ n := by omega
      have hm : (2 ^ (n + 1) + j) % 4 = 2 := by omega
      have hm0 : ¬ (2 ^ (n + 1) + j) % 4 = 0 := by omega
      have h0 : ¬ j % 4 = 0 := by omega
      rw [if_neg hne, a_eq (2 ^ (n + 1) + j), a_eq j, if_neg hm0, if_pos hm, if_neg h0, if_pos h]
    · have e1 : ¬ (2 ^ (n + 1) + j) % 4 = 0 := by omega
      have e2 : ¬ (2 ^ (n + 1) + j) % 4 = 2 := by omega
      have f1 : ¬ j % 4 = 0 := by omega
      have f2 : ¬ j % 4 = 2 := by omega
      have hj' : a j = a (j / 2) := by rw [a_eq j, if_neg f1, if_neg f2]
      rw [a_eq (2 ^ (n + 1) + j), if_neg e1, if_neg e2, hj',
        show (2 ^ (n + 1) + j) / 2 = 2 ^ n + j / 2 by omega, ih (j / 2) (by omega)]
      have hiff : (j / 2 + 1 = 2 ^ (n - 1)) ↔ (j + 1 = 2 ^ n) := by omega
      by_cases hc : j + 1 = 2 ^ n
      · rw [if_pos (hiff.2 hc), if_pos hc]
      · rw [if_neg (fun h' => hc (hiff.1 h')), if_neg hc]

/-- The turn after step `j`. -/
def t (j : ℕ) : GaussianInt := if a j = 1 then -I else I

lemma dir_succ (k : ℕ) : dir (k + 1) = dir k * t k := rfl

lemma dir_eq (k : ℕ) : dir k = -∏ j ∈ range k, t j := by
  induction k with
  | zero => simp [dir]
  | succ k ih => rw [dir_succ, ih, prod_range_succ, neg_mul]

lemma t_shift (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j + 1 < 2 ^ n) :
    t (2 ^ n + j) = if j + 1 = 2 ^ (n - 1) then -t j else t j := by
  unfold t
  rw [shift n hn j hj]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (a_le_one j) with h | h <;>
    split_ifs <;> simp_all

lemma prod_shift (n : ℕ) (hn : 1 ≤ n) : ∀ i, i ≤ 2 ^ n - 1 →
    ∏ j ∈ range i, t (2 ^ n + j) = (if 2 ^ (n - 1) ≤ i then -1 else 1) * ∏ j ∈ range i, t j := by
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (n - 1) := by positivity
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [prod_range_succ, prod_range_succ, ih (by omega), t_shift n hn i (by omega)]
    by_cases h1 : 2 ^ (n - 1) ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; ring
    · by_cases h3 : i + 1 = 2 ^ (n - 1)
      · rw [if_neg h1, if_pos h3, if_pos (by omega)]; ring
      · rw [if_neg h1, if_neg h3, if_neg (by omega)]; ring

lemma dir_shift (n : ℕ) (hn : 1 ≤ n) (hd : dir (2 ^ n) = 1) (i : ℕ) (hi : i ≤ 2 ^ n - 1) :
    dir (2 ^ n + i) = if 2 ^ (n - 1) ≤ i then dir i else -dir i := by
  have hP : ∏ j ∈ range (2 ^ n), t j = -1 := by
    rw [dir_eq] at hd
    linear_combination -hd
  rw [dir_eq (2 ^ n + i), prod_range_add, hP, prod_shift n hn i hi, dir_eq i]
  split_ifs <;> ring

lemma I_mul_I : I * I = -1 := by decide

lemma dir_pow (n : ℕ) (hn : 1 ≤ n) : dir (2 ^ n) = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    show dir 2 = 1
    rw [dir_succ, dir_succ]
    simp only [dir, t]
    rw [a_eq 0, a_eq 1, a_eq 0]
    norm_num
    rw [I_mul_I]
    ring
  | succ n hn ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hp : 2 ^ (n + 1) = 2 ^ n + (2 ^ n - 1) + 1 := by rw [pow_succ]; omega
    have hlast : t (2 ^ n + (2 ^ n - 1)) = -I := by
      have : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by rw [pow_succ]; omega
      rw [this]; unfold t; rw [if_pos (a_pow_sub_one _)]
    have hprev : t (2 ^ n - 1) = -I := by
      unfold t; rw [if_pos (a_pow_sub_one _)]
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    rw [hp, dir_succ, dir_shift n hn ih _ le_rfl, if_pos (by omega), hlast]
    have : dir (2 ^ n) = dir (2 ^ n - 1) * t (2 ^ n - 1) := by
      rw [← dir_succ, Nat.sub_add_cancel h1]
    rw [← ih, this, hprev]

lemma row_succ (n : ℕ) (hn : 1 ≤ n) :
    row (n + 1) = row n ++ ((row n).take (2 ^ (n - 1))).map (fun z => -z) ++
      (row n).drop (2 ^ (n - 1)) := by
  set h := 2 ^ (n - 1) with hh
  have h2 : 2 ^ n = h + h := by
    rw [hh, ← two_mul, ← pow_succ']; congr 1; omega
  have hd := dir_pow n hn
  have L1 : List.range (2 ^ (n + 1)) =
      List.range (2 ^ n) ++ (List.range (2 ^ n)).map (fun x => 2 ^ n + x) := by
    rw [pow_succ, mul_two, List.range_add]
  have L2 : List.range (2 ^ n) = List.range h ++ (List.range h).map (fun x => h + x) := by
    rw [h2, List.range_add]
  have T : ((List.range (2 ^ n)).map dir).take h = (List.range h).map dir := by
    rw [L2, List.map_append, List.take_left' (by simp)]
  have D : ((List.range (2 ^ n)).map dir).drop h =
      ((List.range h).map (fun x => h + x)).map dir := by
    rw [L2, List.map_append, List.drop_left' (by simp)]
  have S : ((List.range (2 ^ n)).map (fun x => 2 ^ n + x)).map dir =
      ((List.range h).map dir).map (fun z => -z) ++
        ((List.range h).map (fun x => h + x)).map dir := by
    rw [L2, List.map_append, List.map_append]
    congr 1
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro i hi
      have hi' : i < h := List.mem_range.1 hi
      simp only [Function.comp_apply]
      rw [dir_shift n hn hd i (by omega), if_neg (by omega)]
    · rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi' : i < h := List.mem_range.1 hi
      simp only [Function.comp_apply]
      rw [dir_shift n hn hd (h + i) (by omega), if_pos (by omega)]
  unfold row
  rw [L1, List.map_append, S, T, D, List.append_assoc]

lemma dir_one : dir 1 = I := by
  rw [dir_succ]
  unfold t
  rw [a_eq 0]
  simp [dir]

lemma row_zero : row 0 = [-1] := rfl

lemma row_one : row 1 = [-1, I] := by
  unfold row
  rw [show List.range (2 ^ 1) = [0, 1] by rfl]
  simp only [List.map_cons, List.map_nil, dir_one]
  rfl

theorem main' :
    row 0 = [-1] ∧
    row 1 = [-1, I] ∧
    row 2 = [-1, I, 1, I] ∧
    row 3 = [-1, I, 1, I, 1, -I, 1, I] ∧
    row 4 = [-1, I, 1, I, 1, -I, 1, I, 1, -I, -1, -I, 1, -I, 1, I] ∧
    ∀ n, 1 ≤ n →
      row (n + 1) = row n ++ ((row n).take (2 ^ (n - 1))).map (fun z => -z) ++
        (row n).drop (2 ^ (n - 1)) := by
  have r2 : row 2 = [-1, I, 1, I] := by
    rw [row_succ 1 le_rfl, row_one]; decide
  have r3 : row 3 = [-1, I, 1, I, 1, -I, 1, I] := by
    rw [row_succ 2 (by norm_num), r2]; decide
  have r4 : row 4 = [-1, I, 1, I, 1, -I, 1, I, 1, -I, -1, -I, 1, -I, 1, I] := by
    rw [row_succ 3 (by norm_num), r3]; decide
  exact ⟨row_zero, row_one, r2, r3, r4, row_succ⟩

end OMA.P014577

theorem OMA.solution : type_of% @OMA.S_oeis_a014577.main := OMA.P014577.main'
