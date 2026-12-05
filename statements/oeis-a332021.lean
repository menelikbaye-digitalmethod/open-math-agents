import Mathlib

/-!
# The quadratic-nonresidue counts of A332021

Source: https://oeis.org/A332021
Companion entry: https://oeis.org/A332020

The conjecture in A332020 implies that the number of terms not exceeding x is
about x/2 asymptotically.

Formalization notes:
* The prime at positive index `m` is `Nat.nth Nat.Prime (m - 1)`, since
  Mathlib uses a zero-based index. Residues are squares in that prime's
  residue field. Nonresidues are the nonzero elements that are not squares.
* For real `x`, the positive integer indices at most `x` form the interval
  from 1 to its natural floor. Counting members of that interval gives the
  two counting functions in the entries.
* The hypothesis is the A332020 density conjecture, expressed as convergence
  of the residue count divided by `x` to one half. The conclusion is the
  corresponding limit for A332021.
* Enumerating the squares modulo the indexed primes reproduces the
  published terms of both entries through their displayed ranges.
-/

namespace OMA.S_oeis_a332021

/-- The `m`-th prime, with 2 at index 1. -/
noncomputable def primeAt (m : ℕ) : ℕ := Nat.nth Nat.Prime (m - 1)

/-- The quadratic residue test from A332020. -/
def residue (m : ℕ) : Prop := IsSquare (m : ZMod (primeAt m))

/-- The quadratic nonresidue test from A332021. -/
def nonresidue (m : ℕ) : Prop := (m : ZMod (primeAt m)) ≠ 0 ∧ ¬ residue m

/-- Number of entries of A332020 at most `x`. -/
noncomputable def residueCount (x : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).filter residue).card

/-- Number of entries of A332021 at most `x`. -/
noncomputable def nonresidueCount (x : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).filter nonresidue).card

theorem main :
    Filter.Tendsto (fun x : ℝ => (residueCount x : ℝ) / x) Filter.atTop (nhds (1 / 2 : ℝ)) →
    Filter.Tendsto (fun x : ℝ => (nonresidueCount x : ℝ) / x) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a332021
