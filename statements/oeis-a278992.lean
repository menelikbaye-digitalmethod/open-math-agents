import Mathlib

/-!
# A278992: Number of simple chord-labeled chord diagrams with n chords.

Source: https://oeis.org/A278992

Bounded check of the OEIS conjecture: D-finite with recurrence
+(-n+2)*a(n) +(2*n^2-8*n+7)*a(n-1) +(6*n^2-18*n+11)*a(n-2) +(n-1)*(6*n-11)*a(n-3) +2*(n-1)*(n-2)*a(n-4)=0.
Checked on the listed OEIS terms only (n ≤ 19). The full conjecture is not formalized.

Conventions: offset 1. `a 0` is a placeholder.
-/

namespace OMA.S_oeis_a278992

/-- Listed OEIS terms, offset 1. -/
def a (n : ℕ) : ℤ :=
  [0, 0, 1, 1, 21, 168, 1968, 26094, 398653, 6872377, 132050271, 2798695656,
    64866063276, 1632224748984, 44316286165297, 1291392786926821,
    40202651019430461, 1331640833909877144, 46762037794122159492,
    1735328399106396110310].getD n 0

/-- The recurrence holds for 5 ≤ n ≤ 19 on the listed terms. -/
theorem main : ∀ n : ℕ, 5 ≤ n → n ≤ 19 →
    (2 - (n : ℤ)) * a n + (2 * (n : ℤ)^2 - 8 * n + 7) * a (n - 1)
    + (6 * (n : ℤ)^2 - 18 * n + 11) * a (n - 2)
    + ((n : ℤ) - 1) * (6 * n - 11) * a (n - 3)
    + 2 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a278992
