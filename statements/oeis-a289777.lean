import Mathlib

/-!
# OEIS A289777: largest spectral component of the prime characteristic function

Source: https://oeis.org/A289777

Credit: @max-otc

Claim: lim_{n→∞} |4·a(n)/n - 1| = 1/3, where a(n) is the (1-based) position of the largest
|DFT| component of the list of prime indicators of 1..n, excluding the first and last components.
Conventions: offset 4. Positions p run over 2..n-1, with p = k+1 for DFT index k in 1..n-2.
The smallest position wins ties. Limit is taken in ℝ.
Not stated here: nothing omitted.
-/

namespace OMA.S_oeis_a289777

/-- Squared modulus of the DFT component with 0-based index k of the list of prime
indicators of 1..n. -/
noncomputable def power (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n,
      if (j + 1).Prime then Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ)) else 0) ^ 2
  + (∑ j ∈ Finset.range n,
      if (j + 1).Prime then Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (n : ℝ)) else 0) ^ 2

/-- A289777: smallest 1-based position p in 2..n-1 whose component (index p-1) has maximal
modulus among those positions. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | 2 ≤ p ∧ p ≤ n - 1 ∧
    ∀ q : ℕ, 2 ≤ q → q ≤ n - 1 → power n (q - 1) ≤ power n (p - 1)}

theorem main : Filter.Tendsto (fun n : ℕ => |4 * (a n : ℝ) / (n : ℝ) - 1|)
    Filter.atTop (nhds (1 / 3 : ℝ)) := by
  sorry

end OMA.S_oeis_a289777
