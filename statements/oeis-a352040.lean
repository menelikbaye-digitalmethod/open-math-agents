import Mathlib

/-!
# OEIS A352040: powers of 2 containing every digit at least n times

Source: https://oeis.org/A352040 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the least number k such that 2^k contains each of the 10 digits
at least n times (offset 1; data 68, 88, 119, 200, ...; 2^68 =
295147905179352825856).

Conjecture: a(n) ~ c*n, where c = 10*log_2(10) = 33.21928... .

Formalization notes:
* "2^k contains digit d at least n times" counts d among the decimal digits of
  2^k: `(Nat.digits 10 (2 ^ k)).count d ≥ n`, for each d < 10.
* a(n) is the least such k (`sInf`). Were there no such k, `sInf` would give
  0, which would make the asymptotic statement false, not vacuously true.
* `~` is `Asymptotics.IsEquivalent` as n → ∞; log_2(10) is `Real.logb 2 10`.
-/

namespace OMA.S_oeis_a352040

open Filter Asymptotics

/-- A352040(n): the least k such that 2^k contains each decimal digit at least n times. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ d : ℕ, d < 10 → n ≤ (Nat.digits 10 (2 ^ k)).count d}

/-- The conjecture: a(n) ~ 10 * log_2(10) * n. -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 10 * Real.logb 2 10 * n) := by
  sorry

end OMA.S_oeis_a352040
