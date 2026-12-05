import OMAStatements.S_mo_342556
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_mo_342556 Finset Nat

def F (n a s : ℕ) : ℚ := (n+a).descFactorial (n+s)

lemma E (k n m) : closed k n m = k ! * ∑ s ∈ range k, F n ((k+s)/2) s * F m ((k+s-1)/2) s / s ! := by
  simp only [closed, F, descFactorial_eq_factorial_mul_choose]; push_cast; congr 1; exact sum_congr rfl fun _ _ => by ring

def G (n a s) := n ! * ∑ u ∈ range (n+1), F u a s / u !

lemma A (a s n) : G n a s = F n (a+1) (s+1) / (a+1 : ℕ) := by
  induction n with
  | zero => simp [G, F, -descFactorial_succ, succ_descFactorial_succ]; field_simp
  | succ n ih =>
    simp only [G] at *; rw [sum_range_succ, eq_div_of_mul_eq (by positivity) ((mul_comm _ _).trans ih)]
    simp only [F, ← add_assoc, add_right_comm n 1, succ_descFactorial_succ, factorial_succ]
    push_cast; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_342556.main := by
  intro k n m hk
  induction k, hk using le_induction generalizing n m with
  | base => simp [p, closed, sum_range_succ']
  | succ k _ ih =>
    simp only [p, ih, E]
    calc _ = (k+1)! * ∑ s ∈ range k, (F m ((k+s)/2) s / s ! * G n ((k+s-1)/2) s + F m ((k+s-1)/2+1) (s+1) / s ! * G n ((k+s)/2) s) := by
          simp only [G, F, mul_sum, sum_div, ← sum_add_distrib, factorial_succ]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by push_cast; ring_nf
      _ = _ := by
        simp only [A]; congr 1
        set t := fun s => F n ((k+1+s)/2) s * F m ((k+1+s-1)/2) s / (s)!
        rw [← sub_add_cancel (∑ s ∈ range (k+1), t s) (∑ s ∈ range (k+1), s * t s / ((k+1+s)/2 : ℕ)), ← sum_sub_distrib, sum_range_succ, sum_range_succ', sum_add_distrib, show (k+1+k)/2 = k by omega]
        simp only [show (k:ℚ) ≠ 0 by norm_cast; omega, cast_zero, zero_mul, zero_div, add_zero, ne_eq, not_false_eq_true, mul_div_cancel_left₀, sub_self]
        congr 1 <;> refine sum_congr rfl fun s h => ?_ <;> simp only [mem_range, t, F] at h ⊢
        · rw [show (k+s-1)/2+1 = (k+1+s)/2 by omega, show k+1+s-1 = k+s by omega, ← add_assoc, descFactorial_succ, cast_mul, cast_sub (by omega)]
          push_cast; field_simp [show (k+1+s)/2 ≠ 0 by omega]; ring
        · rw [show (k+1+(s+1))/2 = (k+s)/2+1 by omega, show (k+1+(s+1)-1)/2 = (k+s-1)/2+1 by omega, factorial_succ]
          push_cast; field_simp
