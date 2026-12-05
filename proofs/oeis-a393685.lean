import OMAStatements.S_oeis_a393685
import Mathlib

/-!
Disproof of oeis-a393685 as stated. Since `↔` binds more loosely than `→`, the second conjunct
of `main` reads `∀ n, (0 < n → ∀ m, …) ↔ ∃ e, 0 < e ∧ n = (3 ^ e - 1) / 2`. At `n = 0` the left
side holds vacuously, but `(3 ^ e - 1) / 2 ≥ 1` for every `e ≥ 1`, so the right side fails. This
holds for every candidate `runtime`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a393685.main) := by
  rintro ⟨runtime, -, h⟩
  obtain ⟨e, he, h0⟩ := (h 0).mp (fun h1 => absurd h1 (lt_irrefl 0))
  have h3 : 3 ≤ 3 ^ e := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he
  omega
