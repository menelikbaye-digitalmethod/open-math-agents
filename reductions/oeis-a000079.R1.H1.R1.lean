import OMAReductions.R_oeis_a000079_R1
import Mathlib
/-!
# A000079, step `oeis-a000079.R1.H1`: split by stopping time modulo `2^13`
Write `n = 2^s q + r`. For `s` halvings the parity of every iterate is fixed by `r`, so the iterate
after them is `3^a q + c` with constants depending only on `r`; when `3^a < 2^s` and `c < r` it is
below `n` for every `q` (the class has stopping time at most `s`).
* `H1`: the 57 lifts modulo `8192` of the step's classes with stopping time at most `13`
  (finite symbolic certificates);
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a000079_R1_H1_R1
open OMA.S_oeis_a000079

/-- Lifts with stopping time at most `13`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 256 = 27 ∨ n % 256 = 91 ∨ n % 256 = 155 ∨ n % 256 = 251) →
    n % 8192 ∈ ([347, 507, 539, 923, 1019, 1371, 1435, 1531, 1563, 1787, 1947, 2075, 2203, 2331, 2395, 2555, 2587, 2907, 2971, 3067, 3419, 3483, 3579, 3675, 3835, 3995, 4091, 4251, 4443, 4507, 4603, 4859, 4955, 5019, 5115, 5275, 5371, 5467, 5531, 5627, 5723, 5787, 5883, 5979, 6043, 6299, 6491, 6651, 6683, 6747, 7003, 7067, 7259, 7515, 7675, 7771, 8091] : List ℕ) →
    ∃ k : ℕ, hailstoneStep^[k] n < n

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 256 = 27 ∨ n % 256 = 91 ∨ n % 256 = 155 ∨ n % 256 = 251) →
    n % 8192 ∉ ([347, 507, 539, 923, 1019, 1371, 1435, 1531, 1563, 1787, 1947, 2075, 2203, 2331, 2395, 2555, 2587, 2907, 2971, 3067, 3419, 3483, 3579, 3675, 3835, 3995, 4091, 4251, 4443, 4507, 4603, 4859, 4955, 5019, 5115, 5275, 5371, 5467, 5531, 5627, 5723, 5787, 5883, 5979, 6043, 6299, 6491, 6651, 6683, 6747, 7003, 7067, 7259, 7515, 7675, 7771, 8091] : List ℕ) →
    ∃ k : ℕ, hailstoneStep^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a000079_R1.H1 := by
  intro h1' h2'
  intro n h0 h1
  by_cases c : n % 8192 ∈ ([347, 507, 539, 923, 1019, 1371, 1435, 1531, 1563, 1787, 1947, 2075, 2203, 2331, 2395, 2555, 2587, 2907, 2971, 3067, 3419, 3483, 3579, 3675, 3835, 3995, 4091, 4251, 4443, 4507, 4603, 4859, 4955, 5019, 5115, 5275, 5371, 5467, 5531, 5627, 5723, 5787, 5883, 5979, 6043, 6299, 6491, 6651, 6683, 6747, 7003, 7067, 7259, 7515, 7675, 7771, 8091] : List ℕ)
  · exact h1' n h0 h1 c
  · exact h2' n h0 h1 c

end OMA.R_oeis_a000079_R1_H1_R1
