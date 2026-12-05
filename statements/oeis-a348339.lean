import Mathlib

/-!
# First repeated residues in the iteration of squaring

Source: https://oeis.org/A348339
Conjecture: Ya-Ping Lu

Each trajectory starts at a residue modulo 10^n and repeatedly squares.
The first repetition is the first time at which the current residue equals
any earlier residue, and the sequence counts the distinct such times.
The closed form in the entry is the sum of the stated recurrence.
-/

namespace OMA.S_oeis_a348339

open Finset

def step (n x : ℕ) : ℕ := x ^ 2 % 10 ^ n

noncomputable def repeatTime (n x : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ j < t, (step n)^[j] x = (step n)^[t] x}

noncomputable def countTimes (n : ℕ) : ℕ :=
  ((range (10 ^ n)).image (repeatTime n)).card

theorem main :
    (∀ n : ℕ, 5 ≤ n →
      (countTimes n : ℤ) = (countTimes (n - 1) : ℤ) + 2 * (n : ℤ) - 3 -
        ⌈Real.logb 5 (((n : ℝ) - 1) / 16)⌉) ∧
    (∀ n : ℕ, 4 ≤ n →
      IsGreatest {t : ℕ | ∃ x < 10 ^ n, repeatTime n x = t}
        (4 * 5 ^ (n - 2) + (n - 2))) := by
  sorry

end OMA.S_oeis_a348339
