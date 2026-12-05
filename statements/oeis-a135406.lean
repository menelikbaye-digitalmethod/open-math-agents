import Mathlib

/-! # A135406: Sum of squares of gaps between consecutive semiprimes
Source: https://oeis.org/A135406

The proposed Heath-Brown analogue has main term `2 N log N / log log N`;
the proposed Wolf analogue has main term `2 N² / #{s < N : s semiprime}`.
The theorem compares these conjectural formulations under the classical
semiprime counting asymptotic, without asserting either gap conjecture.
-/

open Filter Asymptotics Topology
open scoped BigOperators

namespace OMA.S_oeis_a135406

def Semiprime (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

noncomputable def semiprimesBelow (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter Semiprime

noncomputable def predecessor (m : ℕ) : ℕ := ((semiprimesBelow m).max).getD 0

noncomputable def gapSum (n : ℕ) : ℝ :=
  ∑ m ∈ semiprimesBelow n, if (semiprimesBelow m).Nonempty then ((m : ℝ) - predecessor m)^2 else 0

noncomputable def semiprimeCount (n : ℕ) : ℝ := (semiprimesBelow n).card

noncomputable def countingScale (n : ℕ) : ℝ := (n : ℝ) * Real.log (Real.log n) / Real.log n

noncomputable def heathBrownScale (n : ℕ) : ℝ := 2 * (n : ℝ) * Real.log n / Real.log (Real.log n)

noncomputable def wolfScale (n : ℕ) : ℝ := 2 * (n : ℝ)^2 / semiprimeCount n

/-- In the Wolf formulation the error term is little-o of the main term.
The Heath-Brown sum includes the semiprime at the cutoff, whereas the Wolf
sum and its counting function use the strict cutoff. -/
theorem main :
    (semiprimeCount ~[atTop] countingScale) →
    ((fun n => gapSum (n + 1)) ~[atTop] heathBrownScale ↔
      ∃ error : ℕ → ℝ, error =o[atTop] wolfScale ∧
        ∀ n, gapSum n = wolfScale n + error n) := by sorry

end OMA.S_oeis_a135406
