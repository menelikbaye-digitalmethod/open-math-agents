import OMAReductions.R_oeis_a000079_R1
import Mathlib

/-!
# A000079, step `oeis-a000079.R1.H2`: split by stopping time modulo `2^13`

Write `n = 2^s q + r`. For `s` halvings the parity of every iterate is fixed by `r`, so the iterate
after them is `3^a q + c` with constants depending only on `r`; when `3^a < 2^s` and `c < r` it is
below `n` for every `q` (the class has stopping time at most `s`).

* `H1`: the 57 lifts modulo `8192` of the step's classes with a uniform descent
  (finite symbolic certificates);
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @EtienneLefranc

namespace OMA.R_oeis_a000079_R1_H2_R1

open OMA.S_oeis_a000079

/-- Lifts with a uniform descent at modulus 8192. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 256 = 71 ∨ n % 256 = 103 ∨ n % 256 = 167 ∨ n % 256 = 231) →
    n % 8192 ∈ ([231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023, 2471, 2631, 2663, 3047, 3143, 3495, 3559, 3655, 3687, 3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711, 5031, 5095, 5191, 5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727, 6983, 7079, 7143, 7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911, 8007, 8103, 8167] : List ℕ) →
    ∃ k : ℕ, hailstoneStep^[k] n < n

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 256 = 71 ∨ n % 256 = 103 ∨ n % 256 = 167 ∨ n % 256 = 231) →
    n % 8192 ∉ ([231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023, 2471, 2631, 2663, 3047, 3143, 3495, 3559, 3655, 3687, 3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711, 5031, 5095, 5191, 5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727, 6983, 7079, 7143, 7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911, 8007, 8103, 8167] : List ℕ) →
    ∃ k : ℕ, hailstoneStep^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a000079_R1.H2 := by
  intro h1' h2'
  intro n h0 h1
  by_cases c : n % 8192 ∈ ([231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023, 2471, 2631, 2663, 3047, 3143, 3495, 3559, 3655, 3687, 3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711, 5031, 5095, 5191, 5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727, 6983, 7079, 7143, 7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911, 8007, 8103, 8167] : List ℕ)
  · exact h1' n h0 h1 c
  · exact h2' n h0 h1 c

end OMA.R_oeis_a000079_R1_H2_R1
