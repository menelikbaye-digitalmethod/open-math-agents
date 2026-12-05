import OMAStatements.S_mo_416024
import Mathlib

open OMA.S_mo_416024

theorem OMA.solution : type_of% @OMA.S_mo_416024.main := by
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun t =>
    (1, 9 * (t + 1) ^ 4 - 3 * (t + 1), 9 * (t + 1) ^ 3 - 1, 9 * (t + 1) ^ 4)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro a b h
    have h4 : 9 * (a + 1) ^ 4 = 9 * (b + 1) ^ 4 := congrArg (fun p => p.2.2.2) h
    have : (a + 1) ^ 4 = (b + 1) ^ 4 := by omega
    have := Nat.pow_left_injective (by norm_num : (4 : ℕ) ≠ 0) this
    omega
  · intro t
    have hp4 : t + 1 ≤ (t + 1) ^ 4 := Nat.le_self_pow (by norm_num) (t + 1)
    have hp3 : 1 ≤ (t + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h1 : 3 * (t + 1) ≤ 9 * (t + 1) ^ 4 := by omega
    have h2 : 1 ≤ 9 * (t + 1) ^ 3 := by omega
    show 0 < 1 ∧ 0 < 9 * (t + 1) ^ 4 - 3 * (t + 1) ∧ 0 < 9 * (t + 1) ^ 3 - 1 ∧
      0 < 9 * (t + 1) ^ 4 ∧
      Nat.gcd (Nat.gcd 1 (9 * (t + 1) ^ 4 - 3 * (t + 1))) (Nat.gcd (9 * (t + 1) ^ 3 - 1)
        (9 * (t + 1) ^ 4)) = 1 ∧
      1 ^ 3 + (9 * (t + 1) ^ 4 - 3 * (t + 1)) ^ 3 + (9 * (t + 1) ^ 3 - 1) ^ 3 =
        (9 * (t + 1) ^ 4) ^ 3
    refine ⟨one_pos, by omega, by omega, by omega, by simp, ?_⟩
    zify [h1, h2]
    ring
