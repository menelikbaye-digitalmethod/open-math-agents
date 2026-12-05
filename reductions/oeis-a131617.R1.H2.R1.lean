import OMAReductions.R_oeis_a131617_R1
import Mathlib
/-!
# P89A131617, step `oeis-a131617.R1.H2` (k > 10^9): classes fixed by the last digits of `3^k`
The multiplicative order of `3` modulo `10^3` is `100` and modulo `10^4` is `500`, so the last three
(four) digits of `3^k` depend only on `k mod 100` (`k mod 500`).
* `H1`: the 9 classes modulo `100` whose last three digits of `3^k` contain a `5`;
* `H2`: the further 44 classes modulo `500` whose last four digits contain a `5`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a131617_R1_H2_R1

/-- A `5` among the last three digits. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 9 < k →
  k % 100 ∈ ([8, 33, 34, 55, 56, 57, 66, 67, 71] : List ℕ) →
  5 ∈ Nat.digits 10 (3 ^ k)

/-- A `5` among the last four digits (and not among the last three). -/
def H2 : Prop := ∀ k : ℕ, 10 ^ 9 < k →
  k % 500 ∈ ([46, 69, 70, 78, 79, 83, 84, 109, 119, 125, 148, 159, 160, 161, 175, 176, 192, 193, 194, 210, 211, 212, 221, 222, 232, 242, 243, 247, 268, 331, 336, 337, 364, 365, 373, 385, 386, 387, 390, 435, 458, 474, 477, 480] : List ℕ) →
  5 ∈ Nat.digits 10 (3 ^ k)

/-- No `5` among the last four digits. -/
def H3 : Prop := ∀ k : ℕ, 10 ^ 9 < k →
  k % 100 ∉ ([8, 33, 34, 55, 56, 57, 66, 67, 71] : List ℕ) →
  k % 500 ∉ ([46, 69, 70, 78, 79, 83, 84, 109, 119, 125, 148, 159, 160, 161, 175, 176, 192, 193, 194, 210, 211, 212, 221, 222, 232, 242, 243, 247, 268, 331, 336, 337, 364, 365, 373, 385, 386, 387, 390, 435, 458, 474, 477, 480] : List ℕ) →
  5 ∈ Nat.digits 10 (3 ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a131617_R1.H2 := by
  intro h1 h2 h3 k hk1
  by_cases c1 : k % 100 ∈ ([8, 33, 34, 55, 56, 57, 66, 67, 71] : List ℕ)
  · exact h1 k hk1 c1
  by_cases c2 : k % 500 ∈ ([46, 69, 70, 78, 79, 83, 84, 109, 119, 125, 148, 159, 160, 161, 175, 176, 192, 193, 194, 210, 211, 212, 221, 222, 232, 242, 243, 247, 268, 331, 336, 337, 364, 365, 373, 385, 386, 387, 390, 435, 458, 474, 477, 480] : List ℕ)
  · exact h2 k hk1 c2
  exact h3 k hk1 c1 c2

end OMA.R_oeis_a131617_R1_H2_R1
