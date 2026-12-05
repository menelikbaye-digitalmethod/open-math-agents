import OMAReductions.R_oeis_a087707_R1_H1_R1
import Mathlib

/-!
Reduction of oeis-a087707.R1.H1.R1.H1: split 32 residues mod 729 into four blocks of eight.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087707_R1_H1_R1_H1_R1

/-- Residues 10 … 163 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({10, 49, 64, 121, 130, 136, 145, 163} : Finset ℕ) → n % 9 = 1 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

/-- Residues 175 … 364 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({175, 184, 253, 256, 325, 334, 346, 364} : Finset ℕ) → n % 9 = 1 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

/-- Residues 373 … 550 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({373, 379, 388, 445, 460, 499, 535, 550} : Finset ℕ) → n % 9 = 1 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

/-- Residues 568 … 703 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({568, 577, 589, 649, 661, 670, 688, 703} : Finset ℕ) → n % 9 = 1 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087707_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem h9 hper
  have hOr : n % 729 = 10 ∨ n % 729 = 49 ∨ n % 729 = 64 ∨ n % 729 = 121 ∨ n % 729 = 130 ∨ n % 729 = 136 ∨ n % 729 = 145 ∨ n % 729 = 163 ∨ n % 729 = 175 ∨ n % 729 = 184 ∨ n % 729 = 253 ∨ n % 729 = 256 ∨ n % 729 = 325 ∨ n % 729 = 334 ∨ n % 729 = 346 ∨ n % 729 = 364 ∨ n % 729 = 373 ∨ n % 729 = 379 ∨ n % 729 = 388 ∨ n % 729 = 445 ∨ n % 729 = 460 ∨ n % 729 = 499 ∨ n % 729 = 535 ∨ n % 729 = 550 ∨ n % 729 = 568 ∨ n % 729 = 577 ∨ n % 729 = 589 ∨ n % 729 = 649 ∨ n % 729 = 661 ∨ n % 729 = 670 ∨ n % 729 = 688 ∨ n % 729 = 703 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h1 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h2 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h3 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper
  · exact h4 n hn (by simp [h]) h9 hper

end OMA.R_oeis_a087707_R1_H1_R1_H1_R1
