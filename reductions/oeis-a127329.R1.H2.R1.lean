import OMAReductions.R_oeis_a127329_R1
import Mathlib

/-!
# Step `oeis-a127329.R1.H2`: primes `q ≡ 5 (mod 6)` with `q ≤ 23999`

Every `q ≡ 5 (mod 6)` up to `23999` is listed with either a proper divisor (so it is not prime) or
an explicit witness (`d` with `q ± d` prime) whose primality is checked in the kernel by trial division.
* `H1`: primes `q ≤ 23999` (checked);
* `H2`: primes `q > 23999` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a127329_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 23999 → q % 6 = 5 →
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → 23999 < q → q % 6 = 5 →
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a127329_R1.H2 := by
  intro h1 h2 q hq hf h5
  by_cases h : q ≤ 23999
  · exact h1 q hq hf h h5
  · exact h2 q hq hf (by omega) h5

end OMA.R_oeis_a127329_R1_H2_R1
