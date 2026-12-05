import Mathlib

/-!
# A144709 — sparsity of the squares-gap intervals without a symmetric prime pair

Source: https://oeis.org/A144709
Credit: @trnorga

A144709 lists the integers `m > 1` such that no `k` with `1 ≤ k < m` makes both
`m * m + m - k` and `m * m + m + k` prime, i.e. the open interval `(m^2, (m+1)^2)` contains no
pair of primes symmetric about its midpoint `m * m + m`. The entry conjectures that the intervals
with this property are sparse: the theorem `main` below states that the counting function of
such `m` has asymptotic density zero.
-/

namespace OMA.S_oeis_a144709

/-- `m` has a symmetric prime pair in `(m^2, (m+1)^2)`: there is `k` with `1 ≤ k < m` such that
`m * m + m - k` and `m * m + m + k` are both prime. -/
def HasSymmetricPrimePair (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k < m ∧ (m * m + m - k).Prime ∧ (m * m + m + k).Prime

/-- The number of `m` with `2 ≤ m ≤ x` for which `(m^2, (m+1)^2)` contains no symmetric pair of
primes (the counting function of OEIS A144709). -/
noncomputable def count (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 x).filter (fun m => ¬ HasSymmetricPrimePair m)).card

/-- The conjecture of OEIS A144709: the integers `m` whose interval `(m^2, (m+1)^2)` carries no
symmetric prime pair are sparse, in the sense that their counting function is `o(x)`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → (count x : ℝ) < ε * (x : ℝ) := by
  sorry

end OMA.S_oeis_a144709
