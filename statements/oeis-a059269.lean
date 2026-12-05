import Mathlib

/-!
# A059269: n-th m with 3 ∣ τ(m); a(n) ~ k * n

Sequence A059269: numbers m for which the number of divisors τ(m) is divisible by 3.
First values: 4, 9, 12, 18, 20, 25, 28, 32, 36, 44, 45, 49, 50, 52, 60, 63, ...

Conjecture (Greathouse, corrected by Eldar, Jul 2020): a(n) ~ k * n where
k = 1 / (1 - 6 * ζ(3) / π^2) = 3.7141993349...
The original value k = 3.743455... in Greathouse's formula was wrong; the density
of the sequence is 1 - ζ(3)/ζ(2) = 1 - 6*ζ(3)/π^2 = 0.2692370305... (Sathe, 1945),
so k = 1 / (1 - 6*ζ(3)/π^2).

Note: Mathlib has no real-valued `Real.zeta`, so ζ(3) is written as its defining
series ∑' n, 1/(n+1)^3. `Nat.nth` is 0-indexed, so `a n` uses `n - 1` to match the
OEIS 1-indexing (a(1) = 4); the value at n = 0 is irrelevant to the asymptotic.

Source: https://oeis.org/A059269
Formalization: @ComblocMarket
-/

namespace OMA.S_oeis_a059269
open Filter Topology Asymptotics

/-- ζ(3), as its defining series. -/
noncomputable def zeta3 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n + 1) ^ 3

/-- The corrected constant k = 1 / (1 - 6 * ζ(3) / π^2) = 3.7141993349... -/
noncomputable def k : ℝ := 1 / (1 - 6 * zeta3 / Real.pi ^ 2)

/-- `a n` is the n-th number m with 3 ∣ τ(m), in OEIS 1-indexing. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m => 3 ∣ (Nat.divisors m).card) (n - 1)

theorem main : IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => k * n) := by
  sorry

end OMA.S_oeis_a059269
