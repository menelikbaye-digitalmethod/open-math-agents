import OMAReductions.R_oeis_a060318_R1
import Mathlib
/-!
# Step `oeis-a060318.R1.H1`: classes fixed by the last ternary digits of `2^n - 1`
The multiplicative order of `2` modulo `3^5` is `162` and modulo `3^6` is `486`, so the last
5 (6) ternary digits of `2^n - 1` depend only on `n mod 162` (`n mod 486`).
* `H1`: the 65 classes modulo `162` whose last 5 ternary digits contain a `2`;
* `H2`: the further 16 classes modulo `486` whose last 6 ternary digits contain a `2`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a060318_R1_H1_R1

/-- A `2` among the last 5 ternary digits. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 2 ≤ n → n ≠ 5 →
  n % 162 ∈ ([3, 7, 9, 11, 13, 15, 19, 21, 25, 27, 29, 31, 33, 35, 39, 41, 43, 45, 47, 49, 51, 55, 57, 59, 61, 63, 65, 69, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 105, 107, 111, 115, 117, 119, 123, 125, 127, 129, 133, 135, 137, 139, 141, 143, 147, 149, 151, 153, 155, 159] : List ℕ) →
  2 ∈ Nat.digits 3 (2 ^ n - 1)

/-- A `2` among the last 6 ternary digits (and not among the last 5). -/
def H2 : Prop := ∀ n : ℕ, Odd n → 2 ≤ n → n ≠ 5 →
  n % 486 ∈ ([17, 67, 71, 103, 113, 131, 163, 167, 185, 271, 323, 361, 377, 445, 469, 481] : List ℕ) →
  2 ∈ Nat.digits 3 (2 ^ n - 1)

/-- No `2` among the last 6 ternary digits. -/
def H3 : Prop := ∀ n : ℕ, Odd n → 2 ≤ n → n ≠ 5 →
  n % 162 ∉ ([3, 7, 9, 11, 13, 15, 19, 21, 25, 27, 29, 31, 33, 35, 39, 41, 43, 45, 47, 49, 51, 55, 57, 59, 61, 63, 65, 69, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 105, 107, 111, 115, 117, 119, 123, 125, 127, 129, 133, 135, 137, 139, 141, 143, 147, 149, 151, 153, 155, 159] : List ℕ) →
  n % 486 ∉ ([17, 67, 71, 103, 113, 131, 163, 167, 185, 271, 323, 361, 377, 445, 469, 481] : List ℕ) →
  2 ∈ Nat.digits 3 (2 ^ n - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a060318_R1.H1 := by
  intro h1 h2 h3 n ho hn2 hn5
  by_cases c1 : n % 162 ∈ ([3, 7, 9, 11, 13, 15, 19, 21, 25, 27, 29, 31, 33, 35, 39, 41, 43, 45, 47, 49, 51, 55, 57, 59, 61, 63, 65, 69, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99, 101, 105, 107, 111, 115, 117, 119, 123, 125, 127, 129, 133, 135, 137, 139, 141, 143, 147, 149, 151, 153, 155, 159] : List ℕ)
  · exact h1 n ho hn2 hn5 c1
  by_cases c2 : n % 486 ∈ ([17, 67, 71, 103, 113, 131, 163, 167, 185, 271, 323, 361, 377, 445, 469, 481] : List ℕ)
  · exact h2 n ho hn2 hn5 c2
  exact h3 n ho hn2 hn5 c1 c2

end OMA.R_oeis_a060318_R1_H1_R1
