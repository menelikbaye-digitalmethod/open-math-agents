import OMAReductions.R_Erdos396_erdos_396_R28
import Mathlib

-- Step Erdos396.erdos_396.R28.H1: the top-slice parity split of an ascending factorial, the
-- cancelled form of (n - k - 1)! * centralBinom n, and the n! divisibility criterion.
-- Credit: @faddat

/-!
The `2 m` numbers `2 (a - m) + 1, ..., 2 a` split into the evens `2 (a - i)` and the odds
`2 (a - i) - 1` (induction on `m`). Multiplying the second clause by `n! * n.descFactorial (k + 1)`
turns both sides into `(2 n)!` (`Nat.factorial_mul_ascFactorial`, `Nat.factorial_mul_descFactorial`,
`Nat.choose_mul_factorial_mul_factorial`), and the criterion is cancellation of `(n - k - 1)!`.
-/

namespace OMA.E396R28H1

open Finset

theorem part1 (b : ℕ) : ∀ m : ℕ,
    (2 * b + 1).ascFactorial (2 * m) =
      2 ^ m * (b + m).descFactorial m * ∏ i ∈ Finset.range m, (2 * (b + m - i) - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hD : (b + (m + 1)).descFactorial (m + 1) = (b + m + 1) * (b + m).descFactorial m := by
      rw [show b + (m + 1) = (b + m) + 1 by omega, Nat.succ_descFactorial_succ]
    have hP : ∏ i ∈ Finset.range (m + 1), (2 * (b + (m + 1) - i) - 1) =
        (∏ i ∈ Finset.range m, (2 * (b + m - i) - 1)) * (2 * b + 1 + 2 * m) := by
      rw [Finset.prod_range_succ']
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        omega
      · omega
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.ascFactorial_succ, Nat.ascFactorial_succ, ih,
      hD, hP]
    ring

theorem part2 (m n : ℕ) (h : 2 * m ≤ n) :
    2 ^ m * (n + 1).ascFactorial (n - 2 * m) * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) =
      (n - m).factorial * n.centralBinom := by
  have P1 := part1 (n - m) m
  rw [Nat.sub_add_cancel (by omega : m ≤ n)] at P1
  have F1 := Nat.factorial_mul_ascFactorial (2 * (n - m)) (2 * m)
  rw [show 2 * (n - m) + 2 * m = 2 * n by omega] at F1
  have F2 := Nat.factorial_mul_ascFactorial n (n - 2 * m)
  rw [show n + (n - 2 * m) = 2 * (n - m) by omega] at F2
  have F3 := Nat.factorial_mul_descFactorial (by omega : m ≤ n)
  have F4 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at F4
  have hpos : 0 < n.factorial * n.descFactorial m := by
    apply Nat.mul_pos (Nat.factorial_pos n)
    exact Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc n.factorial * n.descFactorial m *
        (2 ^ m * (n + 1).ascFactorial (n - 2 * m) * ∏ i ∈ Finset.range m, (2 * (n - i) - 1))
      = (n.factorial * (n + 1).ascFactorial (n - 2 * m)) *
          (2 ^ m * n.descFactorial m * ∏ i ∈ Finset.range m, (2 * (n - i) - 1)) := by ring
    _ = (2 * (n - m)).factorial * (2 * (n - m) + 1).ascFactorial (2 * m) := by rw [F2, P1]
    _ = (2 * n).factorial := F1
    _ = n.centralBinom * n.factorial * n.factorial := F4.symm
    _ = n.factorial * n.descFactorial m * ((n - m).factorial * n.centralBinom) := by
      rw [← F3]; ring

end OMA.E396R28H1

open OMA.E396R28H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R28.H1 := by
  refine ⟨fun a m hm => ?_, fun k n h => ⟨part2 (k + 1) n h, ?_⟩⟩
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + m := ⟨a - m, by omega⟩
    rw [show b + m - m = b by omega]
    exact part1 b m
  · rw [part2 (k + 1) n h, ← Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n),
      Nat.mul_dvd_mul_iff_left (Nat.factorial_pos _)]
