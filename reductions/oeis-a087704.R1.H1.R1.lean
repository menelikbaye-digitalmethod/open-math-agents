import OMAReductions.R_oeis_a087704_R1
import Mathlib

/-!
Reduction of oeis-a087704.R1.H1: split 8 residues mod 243 into four pairs.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087704_R1_H1_R1

/-- Residues 1, 10 (mod 243). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([1, 10] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 55, 64 (mod 243). -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([55, 64] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 82, 136 (mod 243). -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([82, 136] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 172, 226 (mod 243). -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([172, 226] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087704_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 243 = 1 ∨ n % 243 = 10 ∨ n % 243 = 55 ∨ n % 243 = 64 ∨ n % 243 = 82 ∨ n % 243 = 136 ∨ n % 243 = 172 ∨ n % 243 = 226 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a087704_R1_H1_R1
