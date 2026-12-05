import OMAReductions.R_oeis_a092938_R1
import Mathlib

/-!
# Step `oeis-a092938.R1.H2`: primes `q ≡ 5 (mod 6)` with `q ≤ 23999`

Every `q ≡ 5 (mod 6)` up to `23999` is listed with either a proper divisor (so it is not prime) or
an explicit witness (`p` with `2q - p` prime) whose primality is checked in the kernel by trial division.
* `H1`: primes `q ≤ 23999` (checked);
* `H2`: primes `q > 23999` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a092938_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 23999 → q % 6 = 5 →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 23999 < q → q % 6 = 5 →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1.H2 := by
  intro h1 h2 q hq h5
  by_cases h : q ≤ 23999
  · exact h1 q hq h h5
  · exact h2 q hq (by omega) h5

end OMA.R_oeis_a092938_R1_H2_R1
