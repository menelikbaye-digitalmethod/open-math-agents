import Mathlib

/-!
# The binomial threshold A078489 and the Beatty index A003258
Sources: https://oeis.org/A078489 and https://oeis.org/A003258
Statement design: @etaubman, PR #19332.
Encoding repair and verification: @rgoldman73-dev.

The PARI program stops on equality, and the table gives a(2)=2; the strict
inequality in the title would give 3. We formalize the tabulated sequence,
following the source's executable definition. Negative lower binomial indices
are zero. For positive n, neither j=0 nor j=1 qualifies; j=n+1 does qualify.

A003258(n) is the unique positive m whose A249115 value is A005206(A003231(n)).
We use the established Beatty formulas for these three auxiliary sequences.
The relation below expresses m=j+n-1 without defining either sequence by
the conjectured relation. This repairs the corrupted Unicode of PR #19332.
-/

namespace OMA.S_oeis_a078489

noncomputable def upperBeatty (n : ℕ) : ℕ :=
  ⌊(n:ℝ)*((5+Real.sqrt 5)/2)⌋₊

noncomputable def complementaryBeatty (m : ℕ) : ℕ :=
  ⌊(m:ℝ)*((5-Real.sqrt 5)/2)⌋₊

noncomputable def hofstadterG (k : ℕ) : ℕ :=
  ⌊((k:ℝ)+1)/((1+Real.sqrt 5)/2)⌋₊

def thresholdIndices (n : ℕ) : Set ℕ :=
  {j | 2≤j ∧ j≤n+1 ∧ Nat.choose n j ≤ Nat.choose (n-1) (j-2)}

theorem main :
    ∀ n : ℕ, 0<n → ∃ j : ℕ, IsLeast (thresholdIndices n) j ∧
      complementaryBeatty (j+n-1) = hofstadterG (upperBeatty n) := by
  sorry

end OMA.S_oeis_a078489
