import OMAStatements.S_oeis_a295293
import Mathlib

/-! A295293: closed form of the sum up to m (K = number of contributing i ≤ m) by induction, then the recurrence follows by `ring`. -/
open OMA.S_oeis_a295293 Finset

lemma c (n m : ℕ) (h : m ≤ n) :
    ((∑ i ∈ Icc 1 m, i * (n - i) * ((n - i + 1) % 2) : ℕ) : ℚ) =
      ((m + n % 2) / 2 : ℕ) * ((((m + n % 2) / 2 : ℕ) + 1) * (n + 2 * (n % 2 : ℕ) -
        (4 * ((m + n % 2) / 2 : ℕ) + 2) / 3) - (n % 2 : ℕ) * (n + (n % 2 : ℕ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
    generalize hq : n % 2 = q
    generalize hK : (m + q) / 2 = K
    obtain e | e := Nat.mod_two_eq_zero_or_one (m + q)
    · rw [show (n - (m + 1) + 1) % 2 = 0 by omega, show (m + 1 + q) / 2 = K by omega]
      simp
    · rw [show (n - (m + 1) + 1) % 2 = 1 by omega, show (m + 1 + q) / 2 = K + 1 by omega]
      push_cast [Nat.cast_sub h]
      linear_combination (n - m - 1 - (2 * K + 2 - q)) *
        (mod_cast (by omega : m + 1 + q = 2 * K + 2) : (m : ℚ) + 1 + q = 2 * K + 2)

theorem OMA.solution : type_of% @OMA.S_oeis_a295293.main := by
  intro n h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  qify
  simp only [Nat.reduceSubDiff, a, c, Nat.div_le_self, (by omega : ∀ y, (y + 4) % 2 = y % 2),
    (by omega : ∀ y q, ((y + 4) / 2 + q) / 2 = (y / 2 + q) / 2 + 1)]
  push_cast
  ring
