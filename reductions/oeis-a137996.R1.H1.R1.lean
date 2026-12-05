import OMAReductions.R_oeis_a137996_R1
import Mathlib

/-!
# Step `oeis-a137996.R1.H1`: even `n` in the window `216 < n ≤ 8000`

For every even `n` in the window an explicit `k` with `n - k(k+1)/2` equal to `0` or prime is listed
and checked in the kernel by trial division.
* `H1`: even `n` with `216 < n ≤ 8000` (checked);
* `H2`: even `n > 8000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a137996_R1_H1_R1

open OMA.S_oeis_a137996

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 216 < n → n ≤ 8000 → Even n → IsPrimeOrZeroPlusTriangular n

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → Even n → IsPrimeOrZeroPlusTriangular n

theorem main : H1 → H2 → OMA.R_oeis_a137996_R1.H1 := by
  intro h1 h2 n hn he
  by_cases h : n ≤ 8000
  · exact h1 n hn h he
  · exact h2 n (by omega) he

end OMA.R_oeis_a137996_R1_H1_R1
