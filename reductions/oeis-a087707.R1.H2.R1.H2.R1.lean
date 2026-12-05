import OMAReductions.R_oeis_a087707_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a087707.R1.H2.R1.H2: split 32 residues mod 729 into four blocks of eight.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087707_R1_H2_R1_H2_R1

/-- Residues 17 … 200 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({17, 29, 38, 107, 110, 179, 188, 200} : Finset ℕ) → n % 9 = 8 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

/-- Residues 218 … 389 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({218, 227, 233, 242, 299, 314, 353, 389} : Finset ℕ) → n % 9 = 8 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

/-- Residues 404 … 542 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({404, 422, 431, 443, 503, 515, 524, 542} : Finset ℕ) → n % 9 = 8 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

/-- Residues 557 … 728 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 1 ≤ n →
  n % 729 ∈ ({557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ) → n % 9 = 8 →
  (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
  ∃ m : ℕ, (OMA.S_oeis_a087707.f^[m] (n : ℚ)).den = 1 ∧
    (n : ℚ) < OMA.S_oeis_a087707.f^[m] (n : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087707_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem h9 hper
  have hOr : n % 729 = 17 ∨ n % 729 = 29 ∨ n % 729 = 38 ∨ n % 729 = 107 ∨ n % 729 = 110 ∨ n % 729 = 179 ∨ n % 729 = 188 ∨ n % 729 = 200 ∨ n % 729 = 218 ∨ n % 729 = 227 ∨ n % 729 = 233 ∨ n % 729 = 242 ∨ n % 729 = 299 ∨ n % 729 = 314 ∨ n % 729 = 353 ∨ n % 729 = 389 ∨ n % 729 = 404 ∨ n % 729 = 422 ∨ n % 729 = 431 ∨ n % 729 = 443 ∨ n % 729 = 503 ∨ n % 729 = 515 ∨ n % 729 = 524 ∨ n % 729 = 542 ∨ n % 729 = 557 ∨ n % 729 = 593 ∨ n % 729 = 632 ∨ n % 729 = 647 ∨ n % 729 = 704 ∨ n % 729 = 713 ∨ n % 729 = 719 ∨ n % 729 = 728 := by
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

end OMA.R_oeis_a087707_R1_H2_R1_H2_R1
