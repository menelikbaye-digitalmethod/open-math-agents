import OMAReductions.R_oeis_a131616_R1
import Mathlib
/-!
# P89A131616, step `oeis-a131616.R1.H2` (k > 10^9): classes fixed by the last digits of `3^k`
The multiplicative order of `3` modulo `10^3` is `100` and modulo `10^4` is `500`, so the last three
(four) digits of `3^k` depend only on `k mod 100` (`k mod 500`).
* `H1`: the 30 classes modulo `100` whose last three digits of `3^k` contain a `6`;
* `H2`: the further 38 classes modulo `500` whose last four digits contain a `6`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a131616_R1_H2_R1

/-- A `6` among the last three digits. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k →
  k % 100 ∈ ([8, 9, 14, 17, 19, 22, 28, 30, 34, 37, 39, 43, 45, 48, 54, 57, 58, 59, 61, 68, 72, 74, 77, 79, 80, 84, 88, 94, 97, 99] : List ℕ) →
  6 ∈ Nat.digits 10 (3 ^ k)

/-- A `6` among the last four digits (and not among the last three). -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k →
  k % 500 ∈ ([16, 24, 41, 53, 63, 96, 98, 101, 105, 107, 120, 126, 149, 162, 182, 189, 195, 202, 206, 213, 215, 218, 223, 229, 244, 250, 252, 300, 304, 327, 338, 391, 403, 440, 451, 455, 467, 481] : List ℕ) →
  6 ∈ Nat.digits 10 (3 ^ k)

/-- No `6` among the last four digits. -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k →
  k % 100 ∉ ([8, 9, 14, 17, 19, 22, 28, 30, 34, 37, 39, 43, 45, 48, 54, 57, 58, 59, 61, 68, 72, 74, 77, 79, 80, 84, 88, 94, 97, 99] : List ℕ) →
  k % 500 ∉ ([16, 24, 41, 53, 63, 96, 98, 101, 105, 107, 120, 126, 149, 162, 182, 189, 195, 202, 206, 213, 215, 218, 223, 229, 244, 250, 252, 300, 304, 327, 338, 391, 403, 440, 451, 455, 467, 481] : List ℕ) →
  6 ∈ Nat.digits 10 (3 ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a131616_R1.H2 := by
  intro h1 h2 h3 k hk1
  by_cases c1 : k % 100 ∈ ([8, 9, 14, 17, 19, 22, 28, 30, 34, 37, 39, 43, 45, 48, 54, 57, 58, 59, 61, 68, 72, 74, 77, 79, 80, 84, 88, 94, 97, 99] : List ℕ)
  · exact h1 k hk1 c1
  by_cases c2 : k % 500 ∈ ([16, 24, 41, 53, 63, 96, 98, 101, 105, 107, 120, 126, 149, 162, 182, 189, 195, 202, 206, 213, 215, 218, 223, 229, 244, 250, 252, 300, 304, 327, 338, 391, 403, 440, 451, 455, 467, 481] : List ℕ)
  · exact h2 k hk1 c2
  exact h3 k hk1 c1 c2

end OMA.R_oeis_a131616_R1_H2_R1
