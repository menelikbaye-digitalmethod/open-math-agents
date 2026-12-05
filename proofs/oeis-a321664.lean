import OMAStatements.S_oeis_a321664
import Mathlib

open OMA.S_oeis_a321664 Nat Multiset

def s n := fib (n / 3 + 2 - n % 3 / 2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321664.main) := fun h => by
  obtain ⟨N, hN⟩ := h s (fun n => fib_pos.2 (by omega)) (fun M => ⟨3 * (M + 1), by simpa [s] using fib_add_two_strictMono.id_le (M + 1)⟩) (fun n => by
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
    all_goals refine ⟨_, _, fib (?_ + 2), _, fib_mono ?_, fib_mono ?_, fib_mono ?_, fib_add_two,
      by simp [s, add_assoc, mul_add_div, cons_swap, ← cons_zero]; rfl⟩ <;> omega)
  simpa [s, mul_add_div, fib_add_two] using hN (3 * (N + 1)) (by omega)
