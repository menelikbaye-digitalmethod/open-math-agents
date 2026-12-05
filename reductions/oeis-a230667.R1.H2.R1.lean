import OMAReductions.R_oeis_a230667_R1
import Mathlib

/-!
# Step `oeis-a230667.R1.H2`: multiplicative-order slice for `m ≡ 3, 17 (mod 20)`

Context: OEIS A230667. `Good x` means `x` is prime or a base-2 Fermat pseudoprime. The step asks,
for `m ≥ 17` with `m % 20 ∈ {3, 17}`, that `m, m + 2, …, m + 10` are not all `Good`.

For a term `x ≥ 17` and a modulus `q ∣ x` with `1 < q < 17`, `x` is not prime, so `Good x` means
`2^(x-1) ≡ 1 (mod x)`, hence `2^(x-1) ≡ 1 (mod q)`, hence `ord_q(2) ∣ x - 1`. The orders are
`ord_9(2) = 6`, `ord_25(2) = 20`, `ord_7(2) = 3`, `ord_11(2) = 10`, `ord_13(2) = 12`. So `9 ∣ x`
(would need `3 ∣ x - 1`) and `25 ∣ x` (would need `5 ∣ x - 1`) always fail, and `q ∣ x` with
`ord_q(2) ∤ x - 1` fails for `q = 7, 11, 13`.

* `H1`: some term has one of these obstructions. Proved in the leaf. It covers 86634 of the 90090
  residue classes of the step modulo `900900` (96.2 %).
* `H2`: no term has one. This is the open remainder: 3456 residue classes modulo `900900`
  (`m ≡ 303, 337, 443, 677, 877, …`), an infinite set, with terms that are prime or pseudoprime
  (e.g. `m = 877`: four of the six terms are prime).

`main` is a case split on the obstruction.
-/
-- Credit: @givanse

namespace OMA.R_oeis_a230667_R1_H2_R1

open OMA.S_oeis_a230667

/-- Some term is divisible by `9` or `25`, or by `q ∈ {7, 11, 13}` with `ord_q(2) ∤ x - 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 17 ≤ m → (m % 20 = 3 ∨ m % 20 = 17) →
    (∃ i < 6, 9 ∣ m + 2 * i ∨ 25 ∣ m + 2 * i ∨ (7 ∣ m + 2 * i ∧ ¬ 3 ∣ m + 2 * i - 1) ∨
      (11 ∣ m + 2 * i ∧ ¬ 10 ∣ m + 2 * i - 1) ∨ (13 ∣ m + 2 * i ∧ ¬ 12 ∣ m + 2 * i - 1)) →
    ¬ ∀ i : ℕ, i < 6 → Good (m + 2 * i)

/-- Remainder: no term has such an obstruction. -/
def H2 : Prop :=
  ∀ m : ℕ, 17 ≤ m → (m % 20 = 3 ∨ m % 20 = 17) →
    ¬ (∃ i < 6, 9 ∣ m + 2 * i ∨ 25 ∣ m + 2 * i ∨ (7 ∣ m + 2 * i ∧ ¬ 3 ∣ m + 2 * i - 1) ∨
      (11 ∣ m + 2 * i ∧ ¬ 10 ∣ m + 2 * i - 1) ∨ (13 ∣ m + 2 * i ∧ ¬ 12 ∣ m + 2 * i - 1)) →
    ¬ ∀ i : ℕ, i < 6 → Good (m + 2 * i)

theorem main : H1 → H2 → OMA.R_oeis_a230667_R1.H2 := by
  intro h1 h2 m hm hr
  by_cases h : ∃ i < 6, 9 ∣ m + 2 * i ∨ 25 ∣ m + 2 * i ∨ (7 ∣ m + 2 * i ∧ ¬ 3 ∣ m + 2 * i - 1) ∨
      (11 ∣ m + 2 * i ∧ ¬ 10 ∣ m + 2 * i - 1) ∨ (13 ∣ m + 2 * i ∧ ¬ 12 ∣ m + 2 * i - 1)
  · exact h1 m hm hr h
  · exact h2 m hm hr h

end OMA.R_oeis_a230667_R1_H2_R1


