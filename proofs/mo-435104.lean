import OMAStatements.S_mo_435104
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ExtendedStirling
open OMA.S_mo_435104 Finset
open scoped BigOperators

set_option maxHeartbeats 1500000 in
theorem marks_cons (w : List Bool) (c : Bool) (u : Fin w.length → Bool) :
    marks (Fin.cons c u) = c.toNat + marks u := by
  simp [marks, Fin.sum_univ_succ]

set_option maxHeartbeats 1500000 in
theorem pathWeight_cons (w : List Bool) (b c : Bool) (u : Fin w.length → Bool) :
    pathWeight (b :: w).get (Fin.cons c u) =
      (if c then b.toNat else 1 + marks u) * pathWeight w.get u := by
  let cu : Fin (w.length + 1) → Bool := Fin.cons c u
  change (∏ i : Fin (w.length + 1),
    if cu i then ((b :: w).get i).toNat else
      1 + ∑ j : Fin (w.length+1), if i < j then (cu j).toNat else 0) = _
  rw [Fin.prod_univ_succ]
  unfold pathWeight
  congr 1
  · simp [cu, Fin.sum_univ_succ, marks]
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [cu, Fin.sum_univ_succ]

set_option maxHeartbeats 1500000 in
def W (b : Bool) (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  k * h k + b.toNat * h (k - 1)

set_option maxHeartbeats 1500000 in
theorem wordSum_cons (b : Bool) (w : List Bool) (k : ℕ) :
    wordSum (b :: w) k = W b (wordSum w) k := by
  classical
  let f (u : Fin (w.length + 1) → Bool) :=
    if marks u + 1 = k then pathWeight (b :: w).get u else 0
  let e := Fin.consEquiv (fun _ : Fin (w.length + 1) => Bool)
  change ∑ u, f u = _
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  have htrue (u : Fin w.length → Bool) :
      f (e (true, u)) = b.toNat * (if marks u + 1 = k - 1 then pathWeight w.get u else 0) := by
    change (if marks (Fin.cons true u) + 1 = k then pathWeight (b :: w).get (Fin.cons true u)
      else 0) = _
    rw [marks_cons, pathWeight_cons]
    have hk : (1 + marks u + 1 = k) ↔ marks u + 1 = k - 1 := by omega
    simp only [Bool.toNat_true, if_true, hk]
    split <;> simp_all
  have hfalse (u : Fin w.length → Bool) :
      f (e (false, u)) = k * (if marks u + 1 = k then pathWeight w.get u else 0) := by
    change (if marks (Fin.cons false u) + 1 = k then pathWeight (b :: w).get (Fin.cons false u)
      else 0) = _
    rw [marks_cons, pathWeight_cons]
    simp only [Bool.toNat_false, zero_add, Bool.false_eq_true, if_false]
    split
    · rename_i hk
      rw [Nat.add_comm 1, hk]
    · simp
  simp_rw [htrue, hfalse, ← Finset.mul_sum]
  exact Nat.add_comm _ _

@[simp] theorem empty_wordSum (k : ℕ) : wordSum [] k = if k = 1 then 1 else 0 := by
  unfold wordSum
  by_cases hk : k = 1
  · subst k
    simp [marks, pathWeight]
  · have hk' : 1 ≠ k := Ne.symm hk
    simp [marks, hk, hk']

@[simp] theorem wordSum_zero (w : List Bool) : wordSum w 0 = 0 := by
  unfold wordSum
  simp

@[simp] theorem wordSum_one (w : List Bool) : wordSum w 1 = 1 := by
  induction w with
  | nil => simp
  | cons b w ih => simp [wordSum_cons, W, ih]

set_option maxHeartbeats 1500000 in
theorem H_bit (b : Bool) (n : ℕ) (hn : n = 0 → b = true) (k : ℕ) :
    H (n.bit b) k = W b (H n) k := by
  rw [H, Nat.bits_append_bit n b hn, wordSum_cons]
  rfl

@[simp] theorem H_zero_col (n : ℕ) : H n 0 = 0 := wordSum_zero _
@[simp] theorem H_one_col (n : ℕ) : H n 1 = 1 := wordSum_one _

set_option maxHeartbeats 1500000 in
def lift (h : ℕ → ℕ) (k : ℕ) : ℚ :=
  ((W true h k : ℕ) : ℚ)

set_option maxHeartbeats 1500000 in
theorem odd_lift (h : ℕ → ℕ) (k : ℕ) :
    ((k : ℚ) * lift h k + lift h (k - 1)) = lift (W true h) k := by
  simp [lift, W]

set_option maxHeartbeats 1500000 in
theorem even_lift (h : ℕ → ℕ) (h0 : h 0 = 0) (h1 : h 1 = 1) (k : ℕ) :
    evenRow (lift h) k = lift (W false h) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [evenRow, lift, W, h0]
  | one => simp [evenRow, lift, W, h0, h1]
  | more k _ ih =>
    rw [evenRow, ih]
    simp only [lift, W, Bool.toNat_true, Bool.toNat_false, zero_mul, add_zero, one_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.add_sub_cancel_right]
    have e : k + 2 - 1 = k + 1 := by omega
    rw [e]
    simp only [Nat.cast_add, Nat.cast_one]
    have hn : (k : ℚ) + 1 ≠ 0 := ne_of_gt (by exact_mod_cast Nat.succ_pos k)
    field_simp [hn]
    ring

set_option maxHeartbeats 1500000 in
theorem bits_all_one (r : ℕ) : (2^r - 1).bits = List.replicate r true := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (2^(r+1) - 1) = Nat.bit true (2^r - 1) := by
      have hn : 0 < (2 : ℕ)^r := Nat.pow_pos (by decide)
      simp [Nat.bit, pow_succ]
      omega
    rw [h, Nat.bits_append_bit _ _ (fun _ => rfl), ih, List.replicate_succ]

set_option maxHeartbeats 1500000 in
theorem wordSum_replicate (r k : ℕ) :
    wordSum (List.replicate r true) k = Nat.stirlingSecond (r+1) k := by
  induction r generalizing k with
  | zero =>
    rcases k with _ | _ | k
    · simp
    · simp [Nat.stirlingSecond_one_right]
    · simp [Nat.stirlingSecond_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ r ih =>
    by_cases hk : k = 0
    · simp [hk]
    · rw [List.replicate_succ, wordSum_cons, Nat.stirlingSecond_succ_left (r+1) k hk]
      simp [W, ih]

set_option maxHeartbeats 1500000 in
theorem entries_eq_lift (n : ℕ) : entries n = lift (H n) := by
  induction n using Nat.binaryRec with
  | zero =>
    funext k
    change (if k=1 ∨ k=2 then (1:ℚ) else 0) = lift (H 0) k
    simp only [H, Nat.zero_bits, empty_wordSum, lift, W, Bool.toNat_true, one_mul]
    rcases k with _ | _ | _ | k <;> simp
  | bit b n ih =>
    by_cases hn : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := hn
      simpa using ih
    · have hn' : n = 0 → b = true := by
        intro he
        cases b <;> simp_all
      have hr : entries (n.bit b) = if b then fun k : ℕ => (k:ℚ)*entries n k + entries n (k-1) else evenRow (entries n) := by
        unfold entries
        rw [Nat.binaryRec_eq b n (Or.inr hn')]
      rw [hr, ih]
      funext k
      rw [show H (n.bit b) = W b (H n) from funext (H_bit b n hn')]
      cases b
      · exact even_lift (H n) (H_zero_col _) (H_one_col _) _
      · exact odd_lift (H n) _

set_option maxHeartbeats 1500000 in
theorem solution : type_of% @OMA.S_mo_435104.main := by
  constructor
  · intro n k hk
    rw [entries_eq_lift]
    simp [lift, W]
  · intro r k hk
    rw [entries_eq_lift]
    simp only [lift, W, Bool.toNat_true, one_mul, H, bits_all_one, wordSum_replicate]
    rw [Nat.stirlingSecond_succ_left (r+1) k (Nat.ne_of_gt hk)]

end ExtendedStirling

/-- The closed finite formula and the all-one Stirling specialization. -/
theorem OMA.solution : type_of% @OMA.S_mo_435104.main := ExtendedStirling.solution
