import OMAStatements.S_oeis_a267708
import Mathlib

open OMA.S_oeis_a267708 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267708.main := fun n => by
  have hs (t : ℕ) : ∀ x : ℤ, state t x = decide (-(t : ℤ) ≤ x ∧ x ≤ 0) := by
    induction t with
    | zero => exact fun x => decide_eq_decide.2 (by omega)
    | succ t ih =>
      intro x
      rw [state, ih, ih, ih, show rule = fun a b c => b || (!a && c) by
        funext a b c; cases a <;> cases b <;> cases c <;> rfl, Bool.eq_iff_iff]
      simp
      omega
  have := Nat.sqrt_le' n
  have := Nat.lt_succ_sqrt' n
  simp only [term, hs]
  generalize n.sqrt = t at *
  by_cases hc : n ≤ t * t + t
  · rw [← Nat.eq_sqrt.2 (⟨by nlinarith, by nlinarith⟩ : 2 * t * (2 * t) ≤ 4 * n ∧ _), pow_mul]
    norm_num
    constructor <;> nlinarith
  · rw [← Nat.eq_sqrt.2 (⟨by nlinarith, by nlinarith⟩ : (2 * t + 1) * (2 * t + 1) ≤ 4 * n ∧ _), pow_succ, pow_mul]
    norm_num
    exact fun _ => by zify at hc; linarith
