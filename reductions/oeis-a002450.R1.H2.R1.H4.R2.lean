import OMAReductions.R_oeis_a002450_R1_H2_R1
import Mathlib

/-!
Reduction R2 of oeis-a002450.R1.H2.R1.H4: alternate 4-block split of the 16 residues
(parallel to the existing deeper mod-16384 R1).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R2

open OMA.S_oeis_a002450

/-- Block 1. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([479, 991, 231, 487] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 2. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([743, 239, 495, 751] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 3. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([1007, 251, 763, 1019] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n
/-- Block 4. -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 1024 ∈ ([255, 511, 767, 1023] : List ℕ) → ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hn ho hmem
  have hOr : n % 1024 = 479 ∨ n % 1024 = 991 ∨ n % 1024 = 231 ∨ n % 1024 = 487 ∨ n % 1024 = 743 ∨ n % 1024 = 239 ∨ n % 1024 = 495 ∨ n % 1024 = 751 ∨ n % 1024 = 1007 ∨ n % 1024 = 251 ∨ n % 1024 = 763 ∨ n % 1024 = 1019 ∨ n % 1024 = 255 ∨ n % 1024 = 511 ∨ n % 1024 = 767 ∨ n % 1024 = 1023 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn ho (by simp [h])
  · exact h1 n hn ho (by simp [h])
  · exact h1 n hn ho (by simp [h])
  · exact h1 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h2 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h3 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])
  · exact h4 n hn ho (by simp [h])

end OMA.R_oeis_a002450_R1_H2_R1_H4_R2
