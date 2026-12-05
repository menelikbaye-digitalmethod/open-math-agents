import OMAStatements.S_oeis_a041042
import Mathlib

namespace OMA.Helpers

open OMA.S_oeis_a041042

theorem betaB (k c : ℕ) :
    beta (6 * (k + 1 + 1) + c) = -2702 * beta (6 * (k + 1) + c) - beta (6 * k + c) := by
  rw [show 6 * (k + 1 + 1) + c = 6 * k + c + 12 by ring, beta, show 6 * k + c + 6 = 6 * (k + 1) + c by ring]

theorem blockS (k : ℕ) : ((block (k + 1)).1 : ℤ) = 51 * (block k).1 + 520 * (block k).2 ∧
    ((block (k + 1)).2 : ℤ) = 260 * (block k).1 + 2651 * (block k).2 := by
  simp [block]

def Q (k : ℕ) : Prop :=
  beta (6 * k + 1) = (-1) ^ k * ((block k).1 : ℤ) ∧
  beta (6 * k + 2) = (-1) ^ k * ((block k).2 : ℤ) ∧
  beta (6 * k + 4) = (-1) ^ k * (((block k).1 + 10 * (block k).2 : ℕ) : ℤ) ∧
  beta (6 * k + 6) = -(-1) ^ k * ((5 * (block k).1 + 51 * (block k).2 : ℕ) : ℤ)

theorem key (k : ℕ) : Q k ∧ Q (k + 1) := by
  induction k with
  | zero => norm_num [Q, block, beta]
  | succ k ih =>
    obtain ⟨⟨a1, a2, a4, a6⟩, b1, b2, b4, b6⟩ := ih
    refine ⟨⟨b1, b2, b4, b6⟩, ?_⟩
    simp only [Q, betaB, a1, a2, a4, a6, b1, b2, b4, b6, Nat.cast_add, Nat.cast_mul, blockS]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end OMA.Helpers

open OMA.Helpers OMA.S_oeis_a041042 in
theorem OMA.solution : type_of% @OMA.S_oeis_a041042.main := by
  intro n
  obtain ⟨⟨h1, h2, h4, h6⟩, -⟩ := key (n / 4)
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  simp only [numerator, part]
  interval_cases n % 4
  · exact ⟨6 * (n / 4) + 1, by rw [h1, abs_mul, Nat.abs_cast]; simp [weights]⟩
  · exact ⟨6 * (n / 4) + 2, by rw [h2, abs_mul, Nat.abs_cast]; simp [weights]⟩
  · exact ⟨6 * (n / 4) + 4, by rw [h4, abs_mul, Nat.abs_cast]; simp [weights]⟩
  · exact ⟨6 * (n / 4) + 6, by rw [h6, abs_mul, Nat.abs_cast]; simp [weights]⟩
