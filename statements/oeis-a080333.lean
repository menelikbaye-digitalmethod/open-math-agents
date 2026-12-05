import Mathlib

/-!
# A080333: Partial sums of A080278.

Source: https://oeis.org/A080333
Credit: @xor2k

Formula line of A080333, verbatim:
  a(n) is conjectured to be asymptotic to n*log(n)/log(3). - Klaus Brockhaus, Mar 23 2003
  [This follows from the asymptotics of A333979. - Pontus von Brömssen, Sep 06 2020]

Formalisation. A080278(n) = (3^(v_3(n) + 1) - 1)/2, where v_3(n) = A007949(n) is the exponent of
the highest power of 3 dividing n (the name line of A080278; v_3(n) = padicValNat 3 n; the
division by 2 is exact). A080333(n) = A080278(1) + ... + A080278(n), offset 1. Asymptotic to
n*log(n)/log(3) means that the ratio of a(n) to n*log(n)/log(3) tends to 1 (log is the natural
logarithm; the ratio is defined for n ≥ 2, and the limit only concerns large n).

Numerical check: a Python copy of the definitions gives 1, 2, 6, 7, 8, 12, 13, 14, 27, 28, 29, 33,
34, 35, 39, 40, 41, 54, 55, 56, 60, 61, 62, 66, 67, 68, 108, ... for n = 1, 2, ...; compared with
DATA: identical for all 61 terms of the entry.
-/

namespace OMA.S_oeis_a080333

/-- A080278(n) = (3^(k+1) - 1)/2, where 3^k is the highest power of 3 dividing n. -/
noncomputable def A080278 (n : ℕ) : ℕ := (3 ^ (padicValNat 3 n + 1) - 1) / 2

/-- A080333(n) = A080278(1) + ... + A080278(n). -/
noncomputable def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, A080278 k

/-- a(n) is asymptotic to n*log(n)/log(3). -/
theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n / Real.log 3))
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a080333
