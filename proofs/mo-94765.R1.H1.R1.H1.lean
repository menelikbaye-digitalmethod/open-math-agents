import OMAReductions.R_mo_94765_R1_H1_R1
import Mathlib

/-! Doubling: `s(2m) + 9 c(m) = 2 s(m)`, by induction on the decimal digits (a digit `d ≥ 5`
becomes `2d - 10` with a carry into a digit that is even, hence at most `8`). With equal digit
sums and different counts `c`, the multiplier `2` separates `a` and `b`. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

open OMA.S_mo_94765 OMA.R_mo_94765_R1

lemma OMA.Mo94765.bigDigits_split (m : ℕ) :
    ((Nat.digits 10 m).filter (fun d => 5 ≤ d)).length =
      ((Nat.digits 10 (m / 10)).filter (fun d => 5 ≤ d)).length +
        (if 5 ≤ m % 10 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by norm_num) hm, List.filter_cons]
    split_ifs with h1 h2 h2 <;> simp_all

lemma OMA.Mo94765.double (m : ℕ) :
    digitSum (2 * m) + 9 * ((Nat.digits 10 m).filter (fun d => 5 ≤ d)).length = 2 * digitSum m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [digitSum]
    have hq := ih (m / 10) (Nat.div_lt_self hm (by norm_num))
    rw [OMA.Mo94765.bigDigits_split m, ds_split m, ds_split (2 * m)]
    by_cases hd : 5 ≤ m % 10
    · have e1 : 2 * m / 10 = 2 * (m / 10) + 1 := by omega
      have e2 : 2 * m % 10 = 2 * (m % 10) - 10 := by omega
      have e3 : digitSum (2 * (m / 10) + 1) = digitSum (2 * (m / 10)) + 1 := by
        rw [ds_split (2 * (m / 10) + 1), ds_split (2 * (m / 10))]
        have : (2 * (m / 10) + 1) / 10 = 2 * (m / 10) / 10 := by omega
        rw [this]; omega
      rw [e1, e2, e3, if_pos hd]; omega
    · have e1 : 2 * m / 10 = 2 * (m / 10) := by omega
      have e2 : 2 * m % 10 = 2 * (m % 10) := by omega
      rw [e1, e2, if_neg hd]; omega

theorem OMA.solution : OMA.R_mo_94765_R1_H1_R1.H1 := by
  intro k a b ha hab hb ha0 hb0 hs hc
  have hb2 : 2 < b := by
    by_contra h
    have ha1 : 1 ≤ a := le_trans (Nat.one_le_pow _ _ (by norm_num)) ha
    have : a = 1 ∧ b = 2 := by omega
    obtain ⟨rfl, rfl⟩ := this
    simp [digitSum] at hs
  refine ⟨2, by norm_num, hb2, ?_⟩
  have h1 := OMA.Mo94765.double a
  have h2 := OMA.Mo94765.double b
  omega
