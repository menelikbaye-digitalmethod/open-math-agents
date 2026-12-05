import OMAReductions.R_oeis_a000079_R1
import Mathlib
/-!
# A000079, step `oeis-a000079.R1.H3`: split by stopping time modulo `2^13`
Write `n = 2^s q + r`. For `s` halvings the parity of every iterate is fixed by `r`, so the iterate
after them is `3^a q + c` with constants depending only on `r`; when `3^a < 2^s` and `c < r` it is
below `n` for every `q` (the class has stopping time at most `s`).
* `H1`: the 57 lifts modulo `8192` of the step's classes with stopping time at most `13`
  (finite symbolic certificates);
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a000079_R1_H3_R1
open OMA.S_oeis_a000079

/-- Lifts with stopping time at most `13`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 256 = 47 ∨ n % 256 = 111 ∨ n % 256 = 207 ∨ n % 256 = 239) →
    n % 8192 ∈ ([207, 303, 367, 463, 623, 719, 815, 879, 975, 1071, 1135, 1231, 1327, 1391, 1647, 1839, 1999, 2031, 2095, 2351, 2415, 2607, 2863, 3023, 3119, 3439, 3887, 4047, 4079, 4463, 4559, 4911, 4975, 5071, 5103, 5327, 5487, 5615, 5743, 5871, 5935, 6095, 6127, 6447, 6511, 6607, 6959, 7023, 7119, 7215, 7375, 7535, 7631, 7791, 7983, 8047, 8143] : List ℕ) →
    ∃ k : ℕ, hailstoneStep^[k] n < n

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 256 = 47 ∨ n % 256 = 111 ∨ n % 256 = 207 ∨ n % 256 = 239) →
    n % 8192 ∉ ([207, 303, 367, 463, 623, 719, 815, 879, 975, 1071, 1135, 1231, 1327, 1391, 1647, 1839, 1999, 2031, 2095, 2351, 2415, 2607, 2863, 3023, 3119, 3439, 3887, 4047, 4079, 4463, 4559, 4911, 4975, 5071, 5103, 5327, 5487, 5615, 5743, 5871, 5935, 6095, 6127, 6447, 6511, 6607, 6959, 7023, 7119, 7215, 7375, 7535, 7631, 7791, 7983, 8047, 8143] : List ℕ) →
    ∃ k : ℕ, hailstoneStep^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a000079_R1.H3 := by
  intro h1' h2'
  intro n h0 h1
  by_cases c : n % 8192 ∈ ([207, 303, 367, 463, 623, 719, 815, 879, 975, 1071, 1135, 1231, 1327, 1391, 1647, 1839, 1999, 2031, 2095, 2351, 2415, 2607, 2863, 3023, 3119, 3439, 3887, 4047, 4079, 4463, 4559, 4911, 4975, 5071, 5103, 5327, 5487, 5615, 5743, 5871, 5935, 6095, 6127, 6447, 6511, 6607, 6959, 7023, 7119, 7215, 7375, 7535, 7631, 7791, 7983, 8047, 8143] : List ℕ)
  · exact h1' n h0 h1 c
  · exact h2' n h0 h1 c

end OMA.R_oeis_a000079_R1_H3_R1
