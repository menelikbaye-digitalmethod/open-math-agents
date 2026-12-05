import Mathlib

open Finset Filter

namespace OMA.S_oeis_a391072

/-- Primes are indexed starting at 1 in A391072. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A391072 counts twin prime candidates after sieving through the previous
prime. We use its published product formula and the first two terms. -/
noncomputable def candidates (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 2 else p n * ∏ i ∈ Ico 2 n, (p i - 2)

/-- The first conjecture in the entry: A391072 tends to infinity. -/
theorem main : Tendsto candidates atTop atTop := by
  sorry

end OMA.S_oeis_a391072
