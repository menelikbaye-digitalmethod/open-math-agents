import OMAReductions.R_oeis_a039508_R1
import Mathlib

/-!
Reduction R2 of oeis-a039508.R1.H2: alternate 4-block split of the 64 residues mod 1024
(parallel to the existing stopping-time R1).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a039508_R1_H2_R2

open OMA.S_oeis_a039508

/-- Block 1. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x →
  x % 1024 ∈ ({3, 7, 11, 27, 43, 59, 91, 99, 123, 131, 135, 155, 171, 187, 199, 231} : Finset ℕ) →
  ∃ i : ℕ, T^[i] x < x ∨ T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)
/-- Block 2. -/
def H2 : Prop := ∀ x : ℕ, 1 ≤ x →
  x % 1024 ∈ ({235, 251, 259, 263, 267, 283, 299, 315, 323, 347, 355, 379, 387, 391, 427, 443} : Finset ℕ) →
  ∃ i : ℕ, T^[i] x < x ∨ T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)
/-- Block 3. -/
def H3 : Prop := ∀ x : ℕ, 1 ≤ x →
  x % 1024 ∈ ({455, 491, 507, 515, 523, 539, 555, 571, 579, 611, 635, 643, 647, 667, 683, 699} : Finset ℕ) →
  ∃ i : ℕ, T^[i] x < x ∨ T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)
/-- Block 4. -/
def H4 : Prop := ∀ x : ℕ, 1 ≤ x →
  x % 1024 ∈ ({743, 747, 763, 771, 775, 795, 835, 859, 891, 903, 923, 939, 955, 967, 999, 1019} : Finset ℕ) →
  ∃ i : ℕ, T^[i] x < x ∨ T^[i] x ∈ ({1, 5, 19, 23, 187, 347} : Finset ℕ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a039508_R1.H2 := by
  intro h1 h2 h3 h4 x hx hmem
  have hOr : x % 1024 = 3 ∨ x % 1024 = 7 ∨ x % 1024 = 11 ∨ x % 1024 = 27 ∨ x % 1024 = 43 ∨ x % 1024 = 59 ∨ x % 1024 = 91 ∨ x % 1024 = 99 ∨ x % 1024 = 123 ∨ x % 1024 = 131 ∨ x % 1024 = 135 ∨ x % 1024 = 155 ∨ x % 1024 = 171 ∨ x % 1024 = 187 ∨ x % 1024 = 199 ∨ x % 1024 = 231 ∨ x % 1024 = 235 ∨ x % 1024 = 251 ∨ x % 1024 = 259 ∨ x % 1024 = 263 ∨ x % 1024 = 267 ∨ x % 1024 = 283 ∨ x % 1024 = 299 ∨ x % 1024 = 315 ∨ x % 1024 = 323 ∨ x % 1024 = 347 ∨ x % 1024 = 355 ∨ x % 1024 = 379 ∨ x % 1024 = 387 ∨ x % 1024 = 391 ∨ x % 1024 = 427 ∨ x % 1024 = 443 ∨ x % 1024 = 455 ∨ x % 1024 = 491 ∨ x % 1024 = 507 ∨ x % 1024 = 515 ∨ x % 1024 = 523 ∨ x % 1024 = 539 ∨ x % 1024 = 555 ∨ x % 1024 = 571 ∨ x % 1024 = 579 ∨ x % 1024 = 611 ∨ x % 1024 = 635 ∨ x % 1024 = 643 ∨ x % 1024 = 647 ∨ x % 1024 = 667 ∨ x % 1024 = 683 ∨ x % 1024 = 699 ∨ x % 1024 = 743 ∨ x % 1024 = 747 ∨ x % 1024 = 763 ∨ x % 1024 = 771 ∨ x % 1024 = 775 ∨ x % 1024 = 795 ∨ x % 1024 = 835 ∨ x % 1024 = 859 ∨ x % 1024 = 891 ∨ x % 1024 = 903 ∨ x % 1024 = 923 ∨ x % 1024 = 939 ∨ x % 1024 = 955 ∨ x % 1024 = 967 ∨ x % 1024 = 999 ∨ x % 1024 = 1019 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h1 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h2 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h3 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])
  · exact h4 x hx (by simp [h])

end OMA.R_oeis_a039508_R1_H2_R2
