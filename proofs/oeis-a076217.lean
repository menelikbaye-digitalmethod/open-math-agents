import OMAStatements.S_oeis_a076217
import Mathlib.Data.Nat.Log

/-! Closed form of `a` on each block `[3^k, 3^(k+1)]` by induction on the index, then `omega` on the four values in the recurrence. -/
open OMA.S_oeis_a076217

lemma S (n : ℕ) : (a n < n+1 → a (n+1) = a n + (n+1)) ∧ (a n = n+1 → a (n+1) = a n) ∧
    (n+1 < a n → a (n+1) = a n + -(n+1)) := by
  simp +contextual [a, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, Int.sub_neg_of_lt]

lemma B (k m : ℕ) (h : 3^k ≤ m) : m ≤ 3*3^k → m = 3*3^k ∧ a m = m ∨ m < 3*3^k ∧
    ((m+3^k)%2 = 0 ∧ 2*a m = (3*3^k:ℕ)-m ∨ (m+3^k)%2 = 1 ∧ 2*a m = (3*3^k+m+1:ℕ)) := by
  induction m, h using Nat.le_induction with
  | base => cases k with
    | zero => decide
    | succ k => have := B k (3^(k+1)); omega
  | succ m h ih => have := S m; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a076217.main := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  have P x y : 3^x < 3^y ↔ x < y := Nat.pow_lt_pow_iff_right (by decide)
  obtain ⟨k, _, _⟩ : ∃ k, 3^k ≤ n ∧ n < 3^(k+1) :=
    ⟨_, Nat.pow_log_le_self 3 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
  have := P 1 (k+1)
  have := B k n
  have := B k (n+1)
  have := B k (n+2)
  have := B k (n+3)
  have := B (k+1) (n+2)
  have := B (k+1) (n+3)
  show _ = -a (n+2) + a (n+1) + a n ↔ _
  refine ⟨fun _ ⟨r, _⟩ => ?_, fun h => by_contra fun _ => h ⟨k+1, by omega⟩⟩
  have := P k r
  have := P r (k+1)
  omega
