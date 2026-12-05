import OMAStatements.S_oeis_a343099
import Mathlib

-- Reduction oeis-a343099.R1 of A343099: every n = 3 mod 8 outside 13 exceptions is a sum of
-- three distinct odd squares, and the exceptions are not.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A343099 to the existence direction
Credit: @loopstudioapp

Proved here: none of the 13 exceptions is a sum of three distinct odd squares. Each is at most
627, so the largest square is at most 25 ^ 2 and every triple has entries below 13; a finite
check over those triples rules all of them out.
Left: every n = 3 mod 8 outside the exceptions is such a sum, split as n = 3 mod 16 (H1) and
n = 11 mod 16 (H2).
-/

namespace OMA.R_oeis_a343099_R1

open OMA.S_oeis_a343099

def H1 : Prop := ∀ n : ℕ, n % 16 = 3 → n ∉ exceptions → IsSumThreeDistinctOddSquares n

def H2 : Prop := ∀ n : ℕ, n % 16 = 11 → n ∉ exceptions → IsSumThreeDistinctOddSquares n

lemma table : ∀ n ∈ exceptions, ∀ c < 13, ∀ b < c, ∀ a < b,
    n ≠ (2 * a + 1) ^ 2 + (2 * b + 1) ^ 2 + (2 * c + 1) ^ 2 := by
  decide

lemma exc_le : ∀ n ∈ exceptions, n ≤ 627 := by
  decide

lemma not_rep {n : ℕ} (hn : n ∈ exceptions) : ¬ IsSumThreeDistinctOddSquares n := by
  rintro ⟨a, b, c, hab, hbc, he⟩
  have hle := exc_le n hn
  have hc : c < 13 := by
    by_contra h
    push_neg at h
    have : (2 * 13 + 1) ^ 2 ≤ (2 * c + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (2 * c + 1) ^ 2 ≤ n := by rw [he]; omega
    omega
  exact table n hn c hc b hbc a hab he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343099.main := by
  intro h1 h2 n hn
  constructor
  · intro hrep hex
    exact not_rep hex hrep
  · intro hex
    have : n % 16 = 3 ∨ n % 16 = 11 := by omega
    rcases this with h | h
    · exact h1 n h hex
    · exact h2 n h hex

end OMA.R_oeis_a343099_R1
