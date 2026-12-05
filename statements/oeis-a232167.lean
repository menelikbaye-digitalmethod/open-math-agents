import Mathlib

/-!
# A232167: ratio of Carmichael numbers to composite k with lambda(k) | 2k-2

Source: https://oeis.org/A232167

Credit: @max-otc

Conjecture: A055553(n)/a(n) has a limit strictly smaller than 1 as n tends to infinity, where
a(n) = A232167(n) counts composite k < 10^n with lambda(k) | 2k-2, and A055553(n) counts
Carmichael numbers below 10^n.
Conventions: offset 1; lambda(k) is the exponent of the unit group (ZMod k)ˣ; Carmichael numbers
are composite k with lambda(k) | k-1 (as in A002997); composite means k ≥ 2 and not prime.
-/

namespace OMA.S_oeis_a232167

/-- Carmichael lambda function: the exponent of the unit group of ZMod k. -/
noncomputable def lam (k : ℕ) : ℕ := Monoid.exponent (ZMod k)ˣ

/-- A232167: composite k < 10^n with lambda(k) dividing 2k-2. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (10 ^ n)).filter
    (fun k => 2 ≤ k ∧ ¬ Nat.Prime k ∧ lam k ∣ 2 * k - 2)).card

/-- A055553: Carmichael numbers (composite k with lambda(k) | k-1) below 10^n. -/
noncomputable def c (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (10 ^ n)).filter
    (fun k => 2 ≤ k ∧ ¬ Nat.Prime k ∧ lam k ∣ k - 1)).card

theorem main : ∃ L : ℝ, L < 1 ∧
    Filter.Tendsto (fun n : ℕ => (c n : ℝ) / (a n : ℝ)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a232167
