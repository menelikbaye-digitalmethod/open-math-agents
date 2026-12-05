import OMAReductions.R_oeis_a087704_R1
import Mathlib

/-!
Reduction of oeis-a087704.R1.H2: split 8 residues mod 243 into four pairs.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087704_R1_H2_R1

/-- Residues 41, 59 (mod 243). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([41, 59] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 68, 113 (mod 243). -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([68, 113] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 122, 140 (mod 243). -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([122, 140] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 194, 230 (mod 243). -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([194, 230] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087704_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 243 = 41 ∨ n % 243 = 59 ∨ n % 243 = 68 ∨ n % 243 = 113 ∨ n % 243 = 122 ∨ n % 243 = 140 ∨ n % 243 = 194 ∨ n % 243 = 230 := by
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

end OMA.R_oeis_a087704_R1_H2_R1
