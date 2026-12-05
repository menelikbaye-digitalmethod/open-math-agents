import OMAReductions.R_oeis_a087704_R1
import Mathlib

/-!
Reduction of oeis-a087704.R1.H4: split 8 residues mod 243 into four pairs.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087704_R1_H4_R1

/-- Residues 26, 80 (mod 243). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([26, 80] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 98, 107 (mod 243). -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([98, 107] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 152, 161 (mod 243). -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([152, 161] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

/-- Residues 179, 233 (mod 243). -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n →
  n % 243 ∈ ([179, 233] : List ℕ) →
  ∃ k : ℕ, (OMA.S_oeis_a087704.iter n k).den = 1 ∧ (n : ℚ) < OMA.S_oeis_a087704.iter n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087704_R1.H4 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 243 = 26 ∨ n % 243 = 80 ∨ n % 243 = 98 ∨ n % 243 = 107 ∨ n % 243 = 152 ∨ n % 243 = 161 ∨ n % 243 = 179 ∨ n % 243 = 233 := by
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

end OMA.R_oeis_a087704_R1_H4_R1
