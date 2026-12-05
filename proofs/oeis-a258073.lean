import OMAStatements.S_oeis_a258073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a258073.main := by
  have key : ∀ n, ∃ p ≤ 73, 1 < p ∧ p ∣ 2 ^ 36 - 1 ∧ p ∣ 1 + 78557 * 2 ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n 36 with h | h
      · interval_cases n <;> decide +kernel
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 36 := ⟨n - 36, by omega⟩
        obtain ⟨p, h1, h2, h3, h4⟩ := ih m (by omega)
        refine ⟨p, h1, h2, h3, ?_⟩
        rw [show 1 + 78557 * 2 ^ (m + 36) = 1 + 78557 * 2 ^ m + 78557 * 2 ^ m * (2 ^ 36 - 1) by
          norm_num [pow_add]; ring]
        exact dvd_add h4 (h3.mul_left _)
  intro n (hn : (1 + 78557 * 2 ^ n).Prime)
  obtain ⟨p, h1, h2, -, h4⟩ := key n
  have := Nat.le_mul_of_pos_right 78557 (show 0 < 2 ^ n by positivity)
  rcases (Nat.dvd_prime hn).1 h4 with h | h <;> omega
