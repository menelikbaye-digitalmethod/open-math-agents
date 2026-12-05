import Mathlib

/-!
# A060355: numbers k such that k and k+1 are powerful numbers

Source: https://oeis.org/A060355
Credit: @jarrettbranch

A060355 lists the numbers `k` such that `k` and `k+1` are both powerful:
`8, 288, 675, 9800, 12167, ...`. The entry records (quoting Guy): *Erdős conjectured in 1975 that
there do not exist three consecutive powerful integers.* It also notes: *The first of a run of three
consecutive powerful numbers (conjectured to be empty) are just those in this sequence and
A076445.*

Conventions:
* A powerful number is a positive integer `n` such that `p^2 ∣ n` for every prime `p ∣ n` (A001694,
  which starts with `1`).
* `main` states that no three consecutive positive integers `n, n+1, n+2` are all powerful.
-/

namespace OMA.S_oeis_a060355

/-- `n` is powerful: `n ≥ 1` and every prime factor of `n` divides it at least twice. -/
def IsPowerful (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- Erdős's conjecture (OEIS A060355): there are no three consecutive powerful integers. -/
theorem main : ¬ ∃ n : ℕ, IsPowerful n ∧ IsPowerful (n + 1) ∧ IsPowerful (n + 2) := by
  sorry

end OMA.S_oeis_a060355
