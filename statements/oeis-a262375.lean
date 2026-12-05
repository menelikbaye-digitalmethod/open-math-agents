import Mathlib

/-!
# OEIS A262375 — Record smallest prime factors of four times a factorial minus one

A262375 compares its record terms with the indices in A099350. Both 0 and 1
are in A099350 and both give the initial value 3. We count ties with the
running maximum so that the comparison includes both initial indices.

Sources: https://oeis.org/A262375 and https://oeis.org/A099350
Credit: @sturdy4days
-/

namespace OMA.S_oeis_a262375

/-- The integer whose least prime factor forms the sequence. -/
def value (n : ℕ) : ℕ := 4 * n.factorial - 1

/-- A262375, with the OEIS offset zero. -/
def term (n : ℕ) : ℕ := (value n).minFac

/-- The indices attaining a running record are exactly those of A099350. -/
theorem main : ∀ n : ℕ, (∀ k < n, term k ≤ term n) ↔ (value n).Prime := by
  sorry

end OMA.S_oeis_a262375
