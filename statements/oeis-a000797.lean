import Mathlib

/-!
# A000797: Numbers that are not the sum of 4 tetrahedral numbers.

Source: https://oeis.org/A000797
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A000797 (N. J. A. Sloane), first comment: It is an open
problem of long standing (Pollock's Conjecture) to show that this sequence is finite.

Conventions:
* The sequence has offset 1 (data 17, 27, 33, 52, 73, 82, 83, 103, 107, 137, 153, 162, ...).
* Tetrahedral numbers are k*(k+1)*(k+2)/6 with k >= 0 (the value 0 for k = 0 lets a sum of 4
  tetrahedral numbers have fewer nonzero summands, matching the data: 17 = 10 + 4 + 1 + 1 + 1 is
  the first term). The terms are the positive n that are not a sum x_0 + ... + x_3 of four
  tetrahedral numbers; `finite` is `Set.Finite`.
-/

namespace OMA.S_oeis_a000797

/-- n is a sum of four tetrahedral numbers (k >= 0). -/
def Sum4 (n : ℕ) : Prop :=
  ∃ x : Fin 4 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n

/-- The conjecture recorded in A000797. -/
theorem main : Set.Finite {n : ℕ | 0 < n ∧ ¬ Sum4 n} := by
  sorry

end OMA.S_oeis_a000797
