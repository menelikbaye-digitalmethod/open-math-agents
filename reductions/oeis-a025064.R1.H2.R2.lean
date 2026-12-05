import OMAReductions.R_oeis_a025064_R1
import Mathlib
/-!
# A025064, step `oeis-a025064.R1.H2`: even tail by the factorisation of `m + 1`
With `a = 1`, `m = b + bc + c` means `m + 1 = (b + 1)(c + 1)`.
* `H1`: `m + 1` has a divisor `d > 1` with `d² < m + 1` (so `m + 1` is neither prime nor the
  square of a prime): take `a = 1`, `b = d - 1`, `c = (m + 1)/d - 1`; `d` is odd, so `d ≥ 3`.
* `H2`: `m + 1` is a prime or the square of a prime (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a025064_R1_H2_R2
open OMA.S_oeis_a025064

/-- `m + 1` has a divisor `d > 1` with `d² < m + 1`. -/
def H1 : Prop := ∀ m : ℕ, 1848 < m → m % 2 = 0 →
  (∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1) → Representable m

/-- `m + 1` has no such divisor: it is a prime or the square of a prime. -/
def H2 : Prop := ∀ m : ℕ, 1848 < m → m % 2 = 0 →
  (¬ ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1) → Representable m

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1.H2 := by
  intro h1 h2 m hm he
  by_cases h : ∃ d : ℕ, 1 < d ∧ d * d < m + 1 ∧ d ∣ m + 1
  · exact h1 m hm he h
  · exact h2 m hm he h

end OMA.R_oeis_a025064_R1_H2_R2
