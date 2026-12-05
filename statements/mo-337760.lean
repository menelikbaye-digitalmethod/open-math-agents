import Mathlib

/-!
# Sets with A - A = C_q but rA ≠ C_q in every large cyclic group

Source: https://mathoverflow.net/questions/337760
Credit: @MBMMurad

The asker quotes a corollary of a 2016 preprint of Ruzsa and a problem of Nathanson, and says that
for their purposes the following weaker statement suffices, asking whether it is true: "For every
r ∈ ℕ there exists a positive integer m such that for every integer q ≥ m the cyclic group C_q of
order q contains a subset A such that A - A = C_q but A^{+r} ≠ C_q", where A^{+r} is the set of
sums x₁ + ⋯ + x_r of r elements of A. We state it as asked.

Conventions: C_q is `ZMod q`; for q ≥ 1, a subset is all of C_q iff it has q elements. The r-fold
sumset allows repeated summands; for r = 0 it is {0}.
-/

namespace OMA.S_mo_337760

/-- `A - A`. -/
def differenceSet {q : ℕ} (A : Finset (ZMod q)) : Finset (ZMod q) :=
  (A ×ˢ A).image (fun p => p.1 - p.2)

/-- The `r`-fold sumset `A^{+r}`. -/
def sumPower {q : ℕ} (A : Finset (ZMod q)) : ℕ → Finset (ZMod q)
  | 0 => {0}
  | r + 1 => (sumPower A r ×ˢ A).image (fun p => p.1 + p.2)

/-- `A - A` is all of `ZMod q` but `A^{+r}` is not. -/
def IsWitness {q : ℕ} (r : ℕ) (A : Finset (ZMod q)) : Prop :=
  (differenceSet A).card = q ∧ (sumPower A r).card < q

/-- For every r there is m such that every cyclic group of order q ≥ m has such a set. -/
theorem main : ∀ r : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ q : ℕ, m ≤ q → ∃ A : Finset (ZMod q), IsWitness r A := by
  sorry

end OMA.S_mo_337760
