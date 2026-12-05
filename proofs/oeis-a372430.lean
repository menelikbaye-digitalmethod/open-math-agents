import OMAStatements.S_oeis_a372430

-- Counterexample: k = 2^87 + 2^49 has binary indices 50 and 88, and prime(50) = 229,
-- prime(88) = 457 both divide k.

open OMA.S_oeis_a372430

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a372430.main) := fun h => by
  have p : ∀ n m, Nat.count Nat.Prime m = n - 1 → m.Prime → prime n = m := fun n m h hm => by
    rw [prime, ← h]
    exact Nat.nth_count hm
  refine absurd (h (2 ^ 87 + 2 ^ 49) (by positivity) ?_) (by norm_num)
  rintro i ⟨hi, hb⟩
  refine ⟨hi, ?_⟩
  rcases (by decide +kernel : ∀ j < 88, (2 ^ 87 + 2 ^ 49).testBit j = true → j = 49 ∨ j = 87) _
    ((Nat.pow_lt_pow_iff_right (by norm_num)).1
      (lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hb) (by norm_num))) hb with h | h
  · rw [show i = 50 by omega,
      p 50 229 (by rw [Nat.count_eq_card_filter_range]; decide +kernel) (by norm_num)]
    norm_num
  · rw [show i = 88 by omega,
      p 88 457 (by rw [Nat.count_eq_card_filter_range]; decide +kernel) (by norm_num)]
    norm_num
