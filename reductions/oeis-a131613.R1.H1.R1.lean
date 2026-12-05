import OMAReductions.R_oeis_a131613_R1
import Mathlib
/-!
# P89A131613, step `oeis-a131613.R1.H1` (40000 ≤ k ≤ 10^9): classes fixed by the last digits of `3^k`
The multiplicative order of `3` modulo `10^3` is `100` and modulo `10^4` is `500`, so the last three
(four) digits of `3^k` depend only on `k mod 100` (`k mod 500`).
* `H1`: the 32 classes modulo `100` whose last three digits of `3^k` contain a `9`;
* `H2`: the further 33 classes modulo `500` whose last four digits contain a `9`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a131613_R1_H1_R1

/-- A `9` among the last three digits. -/
def H1 : Prop := ∀ k : ℕ, 40000 ≤ k → k ≤ 10 ^ 9 →
  k % 100 ∈ ([2, 6, 10, 14, 15, 18, 22, 26, 27, 28, 30, 31, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 73, 74, 76, 78, 82, 86, 90, 94, 97, 98] : List ℕ) →
  9 ∈ Nat.digits 10 (3 ^ k)

/-- A `9` among the last four digits (and not among the last three). -/
def H2 : Prop := ∀ k : ℕ, 40000 ≤ k → k ≤ 10 ^ 9 →
  k % 500 ∈ ([9, 25, 35, 36, 61, 64, 93, 121, 179, 180, 183, 219, 237, 259, 265, 275, 284, 285, 311, 343, 347, 348, 360, 371, 377, 392, 412, 432, 433, 456, 468, 469, 487] : List ℕ) →
  9 ∈ Nat.digits 10 (3 ^ k)

/-- No `9` among the last four digits. -/
def H3 : Prop := ∀ k : ℕ, 40000 ≤ k → k ≤ 10 ^ 9 →
  k % 100 ∉ ([2, 6, 10, 14, 15, 18, 22, 26, 27, 28, 30, 31, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 73, 74, 76, 78, 82, 86, 90, 94, 97, 98] : List ℕ) →
  k % 500 ∉ ([9, 25, 35, 36, 61, 64, 93, 121, 179, 180, 183, 219, 237, 259, 265, 275, 284, 285, 311, 343, 347, 348, 360, 371, 377, 392, 412, 432, 433, 456, 468, 469, 487] : List ℕ) →
  9 ∈ Nat.digits 10 (3 ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a131613_R1.H1 := by
  intro h1 h2 h3 k hk1 hk2
  by_cases c1 : k % 100 ∈ ([2, 6, 10, 14, 15, 18, 22, 26, 27, 28, 30, 31, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 73, 74, 76, 78, 82, 86, 90, 94, 97, 98] : List ℕ)
  · exact h1 k hk1 hk2 c1
  by_cases c2 : k % 500 ∈ ([9, 25, 35, 36, 61, 64, 93, 121, 179, 180, 183, 219, 237, 259, 265, 275, 284, 285, 311, 343, 347, 348, 360, 371, 377, 392, 412, 432, 433, 456, 468, 469, 487] : List ℕ)
  · exact h2 k hk1 hk2 c2
  exact h3 k hk1 hk2 c1 c2

end OMA.R_oeis_a131613_R1_H1_R1
