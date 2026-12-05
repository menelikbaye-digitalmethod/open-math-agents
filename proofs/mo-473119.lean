import OMAStatements.S_mo_473119

namespace OMA.Mo473119
open Polynomial

noncomputable def rising (m : ℕ) : ℤ[X] := ascPochhammer ℤ m

noncomputable def rowA (P : ℤ[X]) : ℤ[X] := X * P

noncomputable def rowB (P : ℤ[X]) : ℤ[X] := X * (P.comp (X + 1) - P)

noncomputable def Q2 (f : ℕ) (P : ℤ[X]) : ℤ[X] := (rowB^[f]) (rowA P)

lemma Q13 (m : ℕ) : rising (m + 1) = X * rising m + C (m : ℤ) * rising m := by
  simp only [rising, ascPochhammer_succ_right, C_eq_natCast]
  ring

lemma Q24 (m k : ℕ) : (rising m).coeff k = (Nat.stirlingFirst m k : ℤ) := by
  induction m generalizing k with
  | zero => cases k <;> simp [rising, coeff_one]
  | succ m ih =>
    rw [Q13, coeff_add, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, ih]
      cases m <;> simp
    | succ k =>
      rw [coeff_X_mul, ih, ih, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
      exact add_comm _ _

lemma Q25 (m : ℕ) : rowA (rising m) = rising (m + 1) - C (m : ℤ) * rising m := by
  rw [rowA, Q13, add_sub_cancel_right]

lemma Q26 (m : ℕ) : rowB (rising m) = C (m : ℤ) * rising m := by
  rw [rowB, mul_sub]
  change X * (ascPochhammer ℤ m).comp (X + 1) - X * rising m = _
  rw [← ascPochhammer_succ_left]
  change rising (m + 1) - X * rising m = _
  rw [Q13, add_sub_cancel_left]

lemma Q30 (P Q : ℤ[X]) : rowB (P - Q) = rowB P - rowB Q := by
  simp only [rowB, sub_comp]
  ring

lemma Q20 (c : ℤ) (P : ℤ[X]) : rowB (C c * P) = C c * rowB P := by
  simp only [rowB, mul_comp, C_comp]
  ring

lemma Q8 (f : ℕ) (P Q : ℤ[X]) :
    (rowB^[f]) (P - Q) = (rowB^[f]) P - (rowB^[f]) Q := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [Function.iterate_succ_apply', ih, Q30]

lemma Q7 (f : ℕ) (c : ℤ) (P : ℤ[X]) :
    (rowB^[f]) (C c * P) = C c * (rowB^[f]) P := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [Function.iterate_succ_apply', ih, Q20]

lemma Q5 (f m : ℕ) : (rowB^[f]) (rising m) = C ((m : ℤ)^f) * rising m := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply', ih, Q20, Q26, pow_succ, map_mul, mul_assoc]

lemma Q22 (f m : ℕ) :
    Q2 f (rising m) =
      C ((m + 1 : ℤ)^f) * rising (m + 1) - C ((m : ℤ)^(f + 1)) * rising m := by
  rw [Q2, Q25, Q8, Q7, Q5, Q5,
    Nat.cast_add, Nat.cast_one, pow_succ, map_mul]
  ring

end OMA.Mo473119

namespace OMA.Mo473119

open Polynomial OMA.S_mo_473119

noncomputable def Q0 (runs : List ℕ) (P : ℤ[X]) : ℤ[X] :=
  runs.foldl (fun P f => Q2 f P) P

lemma Q27 (f : ℕ) (a : ℤ) (P : ℤ[X]) :
    Q2 f (C a * P) = C a * Q2 f P := by
  unfold Q2 rowA
  rw [mul_left_comm X, Q7]

lemma Q28 (f : ℕ) (P Q : ℤ[X]) :
    Q2 f (P - Q) = Q2 f P - Q2 f Q := by
  simp only [Q2, rowA, mul_sub, Q8]

lemma Q21 (runs : List ℕ) (a : ℤ) (P : ℤ[X]) :
    Q0 runs (C a * P) = C a * Q0 runs P := by
  induction runs generalizing P with
  | nil => rfl
  | cons f runs ih =>
    change Q0 runs (Q2 f (C a * P)) = C a * Q0 runs (Q2 f P)
    rw [Q27, ih]

lemma Q23 (runs : List ℕ) (P Q : ℤ[X]) :
    Q0 runs (P - Q) = Q0 runs P - Q0 runs Q := by
  induction runs generalizing P Q with
  | nil => rfl
  | cons f runs ih =>
    change Q0 runs (Q2 f (P - Q)) =
      Q0 runs (Q2 f P) - Q0 runs (Q2 f Q)
    rw [Q28, ih]

lemma Q15 (runs : List ℕ) (m : ℕ) : reverseEntry runs m 0 = 0 := by
  cases runs <;> simp [reverseEntry]

lemma Q19 (runs : List ℕ) (m i : ℕ) (hi : 0 < i) :
    (Q0 runs (rising m)).coeff i = reverseEntry runs m (m + runs.length + 1 - i) := by
  induction runs generalizing m with
  | nil =>
    change (rising m).coeff i = reverseEntry [] m (m + 1 - i)
    rw [Q24, reverseEntry]
    by_cases h : i ≤ m
    · have hindex : 0 < m + 1 - i ∧ m + 1 - i ≤ m := by omega
      have heq : m - (m + 1 - i) + 1 = i := by omega
      rw [if_pos hindex, heq]
    · have hindex : ¬(0 < m + 1 - i ∧ m + 1 - i ≤ m) := by omega
      rw [if_neg hindex, Nat.stirlingFirst_eq_zero_of_lt (by omega : m < i), Nat.cast_zero]
  | cons f runs ih =>
    change (Q0 runs (Q2 f (rising m))).coeff i =
      reverseEntry (f :: runs) m (m + (runs.length + 1) + 1 - i)
    simp only [Q22, Q23, Q21, coeff_sub, coeff_C_mul, ih]
    have hnext : m + 1 + runs.length + 1 - i = m + (runs.length + 1) + 1 - i := by omega
    have hprev : m + runs.length + 1 - i = (m + (runs.length + 1) + 1 - i) - 1 := by omega
    rw [hnext, hprev, reverseEntry]
    split
    · rename_i hzero
      simp [hzero, Q15]
    · rfl

end OMA.Mo473119

namespace OMA.Mo473119

open Polynomial OMA.S_mo_473119

lemma Q3 (b : Bool) (n : ℕ) (hn : n ≠ 0) :
    (Nat.bit b n).log2 = n.log2 + 1 := by
  have hs : Nat.bit b n >>> 1 ≠ 0 := by
    simpa only [Nat.bit_shiftRight_one] using hn
  simpa only [Nat.bit_shiftRight_one] using Nat.log2_eq_succ_log2_shiftRight hs

lemma Q1 (b : Bool) (n : ℕ) (hn : n ≠ 0) :
    remHigh (Nat.bit b n) = Nat.bit b (remHigh n) := by
  have hlo := (Nat.log2_eq_iff hn).mp rfl
  have hpow : 2 ^ n.log2 ≤ n := hlo.1
  simp only [remHigh, Q3 b n hn, pow_succ]
  cases b <;> simp only [Nat.bit_true_apply, Nat.bit_false_apply] <;> omega

lemma Q12 (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (hr : remHigh n ≠ 0) : gap (Nat.bit b n) = gap n := by
  rw [gap, gap, Q1 b n hn, if_neg (Nat.bit_ne_zero b hr), if_neg hr,
    Q3 b n hn, Q3 b (remHigh n) hr]
  omega

lemma Q9 : runs 0 = [] := by
  rw [runs] <;> simp

lemma Q10 (n : ℕ) (hn : n ≠ 0) :
    runs n = runs (remHigh n) ++ [gap n] := by
  conv_lhs => rw [runs]
  simp [hn]

lemma Q18 (n : ℕ) (hn : n ≠ 0) : runs n ≠ [] := by
  rw [Q10 n hn]
  simp

lemma Q14 {xs ys : List ℕ} (h : xs ≠ []) :
    (xs ++ ys).modifyHead Nat.succ = xs.modifyHead Nat.succ ++ ys := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons a as => rfl

lemma Q4 (n : ℕ) :
    runs (Nat.bit true n) = 0 :: runs n ∧
      runs (Nat.bit false n) = (runs n).modifyHead Nat.succ := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n = 0
  · subst n
    have hn1 : remHigh 1 = 0 := by decide
    have hg1 : gap 1 = 0 := by decide
    simp only [Nat.bit_true_apply, Nat.bit_false_apply, Nat.mul_zero, Nat.zero_add,
      Q9, List.modifyHead_nil, and_true]
    rw [Q10 1 (by decide), hn1, hg1, Q9] <;> rfl
  · have hlt : remHigh n < n := by
      unfold remHigh
      exact Nat.sub_lt (Nat.pos_of_ne_zero hn) (by positivity)
    obtain ⟨it, iff⟩ := ih (remHigh n) hlt
    have hgt : gap (Nat.bit true n) = gap n := by
      by_cases hr : remHigh n = 0
      · simp only [gap, Q1 true n hn, Q3 true n hn, hr]
        norm_num [show Nat.log2 1 = 0 by decide] <;> omega
      · exact Q12 true n hn hr
    constructor
    · rw [Q10 _ (Nat.bit_ne_zero true hn), Q1 true n hn, hgt,
        it, Q10 n hn] <;> rfl
    · rw [Q10 _ (Nat.bit_ne_zero false hn), Q1 false n hn,
        Q10 n hn]
      by_cases hr : remHigh n = 0
      · have hgf : gap (Nat.bit false n) = (gap n).succ := by
          rw [gap, gap, Q1 false n hn, Q3 false n hn, hr]
          simp
        rw [hgf, hr]
        simp [Q9]
      · rw [iff, Q12 false n hn hr, Q14 (Q18 _ hr)]

lemma Q16 (n : ℕ) : (runs n).length = n.bits.count true := by
  induction n using Nat.binaryRec' with
  | zero => simp [Q9]
  | bit b n h ih =>
    cases b
    · rw [(Q4 n).2, List.length_modifyHead, Nat.bits_append_bit n false h]
      simpa using ih
    · rw [(Q4 n).1, Nat.bits_append_bit n true h]
      simp [ih]

lemma Q31 {b : Bool} {n : ℕ} (h : n = 0 → b = true) :
    row (Nat.bit b n) = if b then rowA (row n) else rowB (row n) := by
  unfold row
  rw [Nat.binaryRec_eq b n (Or.inr h)] <;> cases b <;> rfl

lemma Q11 (r s : List ℕ) (P : ℤ[X]) :
    Q0 (r ++ s) P = Q0 s (Q0 r P) := by
  simp only [Q0, List.foldl_append]

lemma Q6 (f : ℕ) (P : ℤ[X]) :
    Q0 [f] P = Q2 f P := rfl

lemma Q17 (n : ℕ) : row n = Q0 (runs n).reverse X := by
  induction n using Nat.binaryRec' with
  | zero => simp [row, Q9, Q0]
  | bit b n h ih =>
    rw [Q31 h]
    cases b
    · have hn : n ≠ 0 := fun hz => Bool.false_ne_true (h hz)
      rw [(Q4 n).2, if_neg Bool.false_ne_true, ih]
      cases hr : runs n with
      | nil => exact (Q18 n hn hr).elim
      | cons a as =>
        simp only [List.modifyHead_cons, List.reverse_cons, Q11,
          Q6, Q2, Function.iterate_succ_apply']
    · rw [(Q4 n).1, if_pos rfl, ih, List.reverse_cons, Q11,
        Q6] <;> rfl

lemma Q29 : rising 1 = (X : ℤ[X]) := by
  simp [rising]

end OMA.Mo473119

open OMA.Mo473119 OMA.S_mo_473119 in
theorem OMA.solution : type_of% @OMA.S_mo_473119.main := by
  intro n k hk _
  rw [Q17, ← Q29, Q19 _ 1 _ hk,
    List.length_reverse, Q16]
  unfold b
  have hidx : 1 + n.bits.count true + 1 - k = n.bits.count true + 2 - k := by omega
  rw [hidx]
