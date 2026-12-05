import OMAReductions.R_oeis_a087704_R1
import Mathlib

/-!
Reduction of oeis-a087704.R1.H3: split 8 residues mod 243 into four pairs.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087704_R1_H3_R1

/-- Residues 16, 25 (mod 243). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([16, 25] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 43, 97 (mod 243). -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([43, 97] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 133, 187 (mod 243). -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([133, 187] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 205, 214 (mod 243). -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([205, 214] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087704_R1.H3 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 243 = 16 ∨ n % 243 = 25 ∨ n % 243 = 43 ∨ n % 243 = 97 ∨ n % 243 = 133 ∨ n % 243 = 187 ∨ n % 243 = 205 ∨ n % 243 = 214 := by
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

end OMA.R_oeis_a087704_R1_H3_R1
