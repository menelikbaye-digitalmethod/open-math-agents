import OMAReductions.R_OeisA259667_conjecture_2_R1
import Mathlib
/-!
# Step `OeisA259667.conjecture_2.R1.H1`: classes fixed by the last ternary digits of `4^j`
The multiplicative order of `4` modulo `3^5` is `81` and modulo `3^6` is `243`, so the last
5 (6) ternary digits of `4^j` depend only on `j mod 81` (`j mod 243`).
* `H1`: the 65 classes modulo `81` whose last 5 ternary digits contain a `2`;
* `H2`: the further 16 classes modulo `243` whose last 6 ternary digits contain a `2`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA259667_conjecture_2_R1_H1_R2

/-- A `2` among the last 5 ternary digits. -/
def H1 : Prop := ∀ j : ℕ, 3^15 ≤ j → j ≤ 3^45 →
  j % 81 ∈ ([2, 3, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80] : List ℕ) →
  2 ∈ Nat.digits 3 (4^j)

/-- A `2` among the last 6 ternary digits (and not among the last 5). -/
def H2 : Prop := ∀ j : ℕ, 3^15 ≤ j → j ≤ 3^45 →
  j % 243 ∈ ([27, 39, 48, 85, 91, 112, 117, 118, 156, 162, 163, 174, 175, 190, 202, 225] : List ℕ) →
  2 ∈ Nat.digits 3 (4^j)

/-- No `2` among the last 6 ternary digits. -/
def H3 : Prop := ∀ j : ℕ, 3^15 ≤ j → j ≤ 3^45 →
  j % 81 ∉ ([2, 3, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80] : List ℕ) →
  j % 243 ∉ ([27, 39, 48, 85, 91, 112, 117, 118, 156, 162, 163, 174, 175, 190, 202, 225] : List ℕ) →
  2 ∈ Nat.digits 3 (4^j)

theorem main : H1 → H2 → H3 → OMA.R_OeisA259667_conjecture_2_R1.H1 := by
  intro h1 h2 h3 j hj1 hj2
  by_cases c1 : j % 81 ∈ ([2, 3, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80] : List ℕ)
  · exact h1 j hj1 hj2 c1
  by_cases c2 : j % 243 ∈ ([27, 39, 48, 85, 91, 112, 117, 118, 156, 162, 163, 174, 175, 190, 202, 225] : List ℕ)
  · exact h2 j hj1 hj2 c2
  exact h3 j hj1 hj2 c1 c2

end OMA.R_OeisA259667_conjecture_2_R1_H1_R2
