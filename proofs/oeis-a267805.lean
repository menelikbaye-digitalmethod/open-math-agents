import OMAStatements.S_oeis_a267805
import Mathlib

namespace A267805Aux

/-- row `t` occupies the cells `-t..t`; the pattern is periodic mod 4 in the distance from the right end and depends on the parity of `t` -/
def p (t : ℕ) (i : ℤ) : Bool :=
  decide (-(t : ℤ) ≤ i ∧ i ≤ t ∧ ((t % 2 = 0 ∧ ((t : ℤ) - i) % 4 ≠ 3) ∨
    (t % 2 = 1 ∧ (i = t ∨ ((t : ℤ) - i) % 4 = 1 ∨ ((t : ℤ) - i) % 4 = 2))))

lemma tr (t : ℕ) (i : ℤ) (l c r : Bool) (hl : p t (i - 1) = l) (hc : p t i = c)
    (hr : p t (i + 1) = r) :
    p (t + 1) i = Nat.testBit 214 (4 * l.toNat + 2 * c.toNat + r.toNat) := by
  cases l <;> cases c <;> cases r <;>
    simp only [p, decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false,
      Nat.testBit_eq_decide_div_mod_eq] at hl hc hr ⊢ <;>
    norm_num <;> push_cast <;> omega

open OMA.S_oeis_a267805 in
lemma cellP (t : ℕ) : ∀ i, cell 214 t i = p t i := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = p 0 i
    unfold p
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> omega
  | succ k ih =>
    intro i
    show ruleOut 214 (cell 214 k (i - 1)) (cell 214 k i) (cell 214 k (i + 1)) = p (k + 1) i
    rw [ih, ih, ih]
    exact (tr k i _ _ _ rfl rfl rfl).symm

/-- the digit contributed by cell `j - n` of row `n` -/
def w (n j : ℕ) : ℤ :=
  if OMA.S_oeis_a267805.cell 214 n ((j : ℤ) - (n : ℤ)) then (2 : ℤ) ^ (2 * n - j) else 0

open OMA.S_oeis_a267805 in
lemma a_w (n : ℕ) : a n = ∑ j ∈ Finset.range (2 * n + 1), w n j := rfl

lemma main_sum (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), w (n + 2) j = 16 * ∑ j ∈ Finset.range (2 * n), w n j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  unfold w
  rw [cellP, cellP]
  have e : p (n + 2) ((j : ℤ) - ((n + 2 : ℕ) : ℤ)) = p n ((j : ℤ) - (n : ℤ)) := by
    unfold p
    apply decide_eq_decide.mpr
    push_cast
    constructor <;> intro h' <;> omega
  rw [e, show 2 * (n + 2) - j = (2 * n - j) + 4 by omega, pow_add]
  split_ifs <;> ring

lemma tail2 (n : ℕ) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ x < 5, p (n + 2) (((2 * n + x : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) = decide (f x)) :
    ∑ x ∈ Finset.range 5, w (n + 2) (2 * n + x) = ∑ x ∈ Finset.range 5, if f x then (2 : ℤ) ^ (4 - x) else 0 := by
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' := Finset.mem_range.mp hx
  unfold w
  rw [cellP, hf x hx', show 2 * (n + 2) - (2 * n + x) = 4 - x by omega]
  by_cases hT : f x <;> simp [hT]

lemma tail0 (n : ℕ) :
    ∑ x ∈ Finset.range 1, w n (2 * n + x) = 1 := by
  have hv : ∀ x ∈ Finset.range 1, w n (2 * n + x) =
      (if x = 0 then (2 : ℤ) ^ (0 - x) else 0) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    unfold w
    rw [cellP]
    have e : p n (((2 * n + x : ℕ) : ℤ) - (n : ℤ)) = decide (x = 0) := by
      unfold p
      apply decide_eq_decide.mpr
      push_cast
      constructor <;> intro h' <;> omega
    rw [e, show 2 * n - (2 * n + x) = 0 - x by omega]
    by_cases hT : x = 0 <;> simp [hT]
  rw [Finset.sum_congr rfl hv]
  decide

open OMA.S_oeis_a267805 in
lemma a_step (n : ℕ) (c : ℤ) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ x < 5, p (n + 2) (((2 * n + x : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) = decide (f x))
    (hc : ∑ x ∈ Finset.range 5, (if f x then (2 : ℤ) ^ (4 - x) else 0) = c + 16) :
    a (n + 2) = 16 * a n + c := by
  rw [a_w, a_w, show 2 * (n + 2) + 1 = 2 * n + 5 by ring, Finset.sum_range_add,
    Finset.sum_range_add, main_sum, tail2 n f hf, hc, tail0]
  ring

open OMA.S_oeis_a267805 in
lemma a_step_even (n : ℕ) (h : n % 2 = 0) : a (n + 2) = 16 * a n + 7 :=
  a_step n 7 (· ≠ 1) (fun x hx => by
    unfold p; apply decide_eq_decide.mpr; push_cast; constructor <;> intro h' <;> omega) (by decide)

open OMA.S_oeis_a267805 in
lemma a_step_odd (n : ℕ) (h : n % 2 = 1) : a (n + 2) = 16 * a n + (-9) :=
  a_step n (-9) (2 ≤ ·) (fun x hx => by
    unfold p; apply decide_eq_decide.mpr; push_cast; constructor <;> intro h' <;> omega) (by decide)

open OMA.S_oeis_a267805 in
lemma recQ (m : ℕ) : (a (m + 4) : ℚ) = 17 * a (m + 2) - 16 * a m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [a_step_even (m + 2) (by omega), a_step_even m h]; push_cast; ring
  · rw [a_step_odd (m + 2) (by omega), a_step_odd m h]; push_cast; ring

end A267805Aux

open OMA.S_oeis_a267805 A267805Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267805.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simpa using recQ m
  rw [show ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) : ℚ⟦X⟧) = 1 - 17 * X ^ 2 + 16 * X ^ 4 by ring]
  have : a 0 = 1 ∧ a 1 = 7 ∧ a 2 = 23 ∧ a 3 = 103 := by decide
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [mul_sub, mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, ← map_ofNat C, this, recQ]
  all_goals ring
