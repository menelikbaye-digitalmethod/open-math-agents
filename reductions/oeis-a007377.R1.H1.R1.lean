import OMAReductions.R_oeis_a007377_R1
import Mathlib
/-!
# A007377, step `oeis-a007377.R1.H1` (`62588 ≤ k ≤ 10^9`): classes fixed by the last digits of `2^k`
For `k ≥ d` the last `d` digits of `2^k` depend only on `k mod 4·5^(d-1)` (the order of `2` modulo
`5^d`): `100` for three digits, `500` for four.
* `H1`: the 19 classes modulo `100` whose last three digits of `2^k` contain a `0`;
* `H2`: the further 41 classes modulo `500` whose last four digits contain a `0`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a007377_R1_H1_R1

/-- A `0` among the last three digits. -/
def H1 : Prop := ∀ k : ℕ, 62588 ≤ k → k ≤ 10 ^ 9 →
  k % 100 ∈ ([2, 3, 4, 5, 6, 10, 11, 12, 17, 22, 23, 42, 43, 62, 63, 79, 82, 83, 88] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- A `0` among the last four digits (and not among the last three). -/
def H2 : Prop := ∀ k : ℕ, 62588 ≤ k → k ≤ 10 ^ 9 →
  k % 500 ∈ ([7, 8, 9, 29, 48, 52, 53, 87, 96, 97, 101, 113, 114, 115, 138, 144, 145, 166, 167, 177, 178, 199, 218, 219, 220, 250, 284, 325, 326, 333, 371, 435, 436, 460, 474, 480, 481, 489, 490, 491, 492] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

/-- No `0` among the last four digits. -/
def H3 : Prop := ∀ k : ℕ, 62588 ≤ k → k ≤ 10 ^ 9 →
  k % 100 ∉ ([2, 3, 4, 5, 6, 10, 11, 12, 17, 22, 23, 42, 43, 62, 63, 79, 82, 83, 88] : List ℕ) →
  k % 500 ∉ ([7, 8, 9, 29, 48, 52, 53, 87, 96, 97, 101, 113, 114, 115, 138, 144, 145, 166, 167, 177, 178, 199, 218, 219, 220, 250, 284, 325, 326, 333, 371, 435, 436, 460, 474, 480, 481, 489, 490, 491, 492] : List ℕ) →
  0 ∈ Nat.digits 10 (2 ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007377_R1.H1 := by
  intro h1 h2 h3 k hk1 hk2
  by_cases c1 : k % 100 ∈ ([2, 3, 4, 5, 6, 10, 11, 12, 17, 22, 23, 42, 43, 62, 63, 79, 82, 83, 88] : List ℕ)
  · exact h1 k hk1 hk2 c1
  by_cases c2 : k % 500 ∈ ([7, 8, 9, 29, 48, 52, 53, 87, 96, 97, 101, 113, 114, 115, 138, 144, 145, 166, 167, 177, 178, 199, 218, 219, 220, 250, 284, 325, 326, 333, 371, 435, 436, 460, 474, 480, 481, 489, 490, 491, 492] : List ℕ)
  · exact h2 k hk1 hk2 c2
  exact h3 k hk1 hk2 c1 c2

end OMA.R_oeis_a007377_R1_H1_R1
