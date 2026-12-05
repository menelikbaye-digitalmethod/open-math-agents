import OMAReductions.R_oeis_a241568_R1
import Mathlib

/-!
Reduction of oeis-a241568.R1.H2: split the six residues mod 13 into three pairs.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a241568_R1_H2_R1

/-- Residues [1, 3] (mod 13). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p →
    (p % 24 = 1 ∨ p % 24 = 23) → (p % 5 = 1 ∨ p % 5 = 4) →
    p % 13 ∈ ([1, 3] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)
/-- Residues [4, 9] (mod 13). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p →
    (p % 24 = 1 ∨ p % 24 = 23) → (p % 5 = 1 ∨ p % 5 = 4) →
    p % 13 ∈ ([4, 9] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)
/-- Residues [10, 12] (mod 13). -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 3 < p →
    (p % 24 = 1 ∨ p % 24 = 23) → (p % 5 = 1 ∨ p % 5 = 4) →
    p % 13 ∈ ([10, 12] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241568_R1.H2 := by
  intro h1 h2 h3 p hp hp3 h24 h5 hmem
  have hOr : p % 13 = 1 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h
  · exact h1 p hp hp3 h24 h5 (by simp [h])
  · exact h1 p hp hp3 h24 h5 (by simp [h])
  · exact h2 p hp hp3 h24 h5 (by simp [h])
  · exact h2 p hp hp3 h24 h5 (by simp [h])
  · exact h3 p hp hp3 h24 h5 (by simp [h])
  · exact h3 p hp hp3 h24 h5 (by simp [h])

end OMA.R_oeis_a241568_R1_H2_R1
