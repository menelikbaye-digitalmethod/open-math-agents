import Mathlib

/-!
# OEIS A308843: sum of third largest parts over partitions of n into 5 squarefree parts

Source: https://oeis.org/A308843

Credit: @max-otc

Claim: a(4*k + 3) < a(4*k + 4) for all k with 4*k + 3 ≥ 195.
Conventions: offset 0. a(n) is defined by the OEIS sum formula over l ≤ k ≤ j ≤ i ≤ n-i-j-k-l, all squarefree, summing the middle part j.
The ℕ truncated subtraction only occurs where the ranges are already empty or harmless.
-/

namespace OMA.S_oeis_a308843

/-- A308843: sum of the middle (third largest) parts over partitions of n into 5 squarefree parts. -/
def a (n : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 (n / 5),
    ∑ k ∈ Finset.Icc l ((n - l) / 4),
      ∑ j ∈ Finset.Icc k ((n - k - l) / 3),
        ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2),
          if Squarefree l ∧ Squarefree k ∧ Squarefree j ∧ Squarefree i ∧
              Squarefree (n - i - j - k - l) then j else 0

theorem main : ∀ k : ℕ, 4 * k + 3 ≥ 195 → a (4 * k + 3) < a (4 * k + 4) := by
  sorry

end OMA.S_oeis_a308843
