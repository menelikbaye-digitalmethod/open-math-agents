import Mathlib

/-!
# A125607: irrationality of a quadratic-residue digit constant

Source: https://oeis.org/A125607
Credit: @stoyanov-x

For each prime `p`, `term` is the lesser member of the least consecutive pair
of positive reduced quadratic residues modulo `p`. The OEIS index begins with
the fourth prime, 7. The source conjectures that the decimal formed from these
terms with one decimal digit per term is irrational.
-/

namespace OMA.S_oeis_a125607

/-- `a` is a quadratic residue modulo `p`. -/
def IsQuadraticResidue (p a : ℕ) : Prop :=
  ∃ x : ℕ, a ≡ x ^ 2 [MOD p]

/-- `a, a + 1` are consecutive positive reduced residues modulo `p`. -/
def IsConsecutiveResiduePair (p a : ℕ) : Prop :=
  1 ≤ a ∧ a + 1 < p ∧
    IsQuadraticResidue p a ∧ IsQuadraticResidue p (a + 1)

/-- The least member of the least consecutive residue pair. -/
noncomputable def term (n : ℕ) : ℕ :=
  sInf {a : ℕ | IsConsecutiveResiduePair (Nat.nth Nat.Prime n) a}

/-- The constant with terms placed in successive decimal positions. -/
noncomputable def residueConstant : ℝ :=
  ∑' n : ℕ, (term (n + 3) : ℝ) / (10 : ℝ) ^ (n + 1)

theorem main : Irrational residueConstant := by
  sorry

end OMA.S_oeis_a125607
