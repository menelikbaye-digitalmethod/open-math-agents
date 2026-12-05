import OMAReductions.R_oeis_a087677_R1_H1_R1
import Mathlib

/-!
Reduction of oeis-a087677.R1.H1.R1.H2: split List residues mod 6561 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087677_R1_H1_R1_H2_R1



/-- Block 1: residues 385 … 5551 (mod 6561). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([385, 2572, 3301, 5488, 439, 1897, 4084, 4813, 445, 1903, 2632, 4090, 1177, 1906, 4093, 5551] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1
/-- Block 2: residues 1933 … 5650 (mod 6561). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([1933, 3391, 5578, 6307, 2704, 4162, 4891, 6349, 526, 3442, 4900, 5629, 547, 2734, 3463, 5650] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1
/-- Block 3: residues 2014 … 5713 (mod 6561). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([2014, 3472, 5659, 6388, 1300, 2029, 3487, 6403, 1309, 4225, 5683, 6412, 1339, 2068, 4255, 5713] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1
/-- Block 4: residues 628 … 5821 (mod 6561). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([628, 1357, 3544, 5002, 679, 3595, 5053, 5782, 1420, 3607, 4336, 6523, 1447, 2176, 4363, 5821] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087677_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 6561 = 385 ∨ n % 6561 = 2572 ∨ n % 6561 = 3301 ∨ n % 6561 = 5488 ∨ n % 6561 = 439 ∨ n % 6561 = 1897 ∨ n % 6561 = 4084 ∨ n % 6561 = 4813 ∨ n % 6561 = 445 ∨ n % 6561 = 1903 ∨ n % 6561 = 2632 ∨ n % 6561 = 4090 ∨ n % 6561 = 1177 ∨ n % 6561 = 1906 ∨ n % 6561 = 4093 ∨ n % 6561 = 5551 ∨ n % 6561 = 1933 ∨ n % 6561 = 3391 ∨ n % 6561 = 5578 ∨ n % 6561 = 6307 ∨ n % 6561 = 2704 ∨ n % 6561 = 4162 ∨ n % 6561 = 4891 ∨ n % 6561 = 6349 ∨ n % 6561 = 526 ∨ n % 6561 = 3442 ∨ n % 6561 = 4900 ∨ n % 6561 = 5629 ∨ n % 6561 = 547 ∨ n % 6561 = 2734 ∨ n % 6561 = 3463 ∨ n % 6561 = 5650 ∨ n % 6561 = 2014 ∨ n % 6561 = 3472 ∨ n % 6561 = 5659 ∨ n % 6561 = 6388 ∨ n % 6561 = 1300 ∨ n % 6561 = 2029 ∨ n % 6561 = 3487 ∨ n % 6561 = 6403 ∨ n % 6561 = 1309 ∨ n % 6561 = 4225 ∨ n % 6561 = 5683 ∨ n % 6561 = 6412 ∨ n % 6561 = 1339 ∨ n % 6561 = 2068 ∨ n % 6561 = 4255 ∨ n % 6561 = 5713 ∨ n % 6561 = 628 ∨ n % 6561 = 1357 ∨ n % 6561 = 3544 ∨ n % 6561 = 5002 ∨ n % 6561 = 679 ∨ n % 6561 = 3595 ∨ n % 6561 = 5053 ∨ n % 6561 = 5782 ∨ n % 6561 = 1420 ∨ n % 6561 = 3607 ∨ n % 6561 = 4336 ∨ n % 6561 = 6523 ∨ n % 6561 = 1447 ∨ n % 6561 = 2176 ∨ n % 6561 = 4363 ∨ n % 6561 = 5821 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a087677_R1_H1_R1_H2_R1
