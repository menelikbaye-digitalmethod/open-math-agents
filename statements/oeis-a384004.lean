import Mathlib

/-!
# OEIS A384004: powerful terms conjecture

Source: https://oeis.org/A384004

Credit: @max-otc

Claim: exactly 8 terms of A384004 (a(n) = smallest k with A010846(k) = n, n ≥ 1) are powerful (in A001694).
Conventions: offset 1; 1 counts as powerful (as in A001694); terms are counted by index n ≥ 1.
A010846(k) counts m in [1, k] whose prime factors all divide k.
-/

namespace OMA.S_oeis_a384004

/-- A010846(k): number of m with 1 ≤ m ≤ k whose set of prime factors is a subset of that of k. -/
def A010846 (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun m => m.primeFactors ⊆ k.primeFactors)).card

/-- A384004(n): smallest positive k with A010846 k = n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ A010846 k = n}

/-- Powerful number: every prime divisor p satisfies p^2 dividing the number (positive). -/
def Powerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

theorem main : {n : ℕ | 1 ≤ n ∧ Powerful (a n)}.ncard = 8 := by
  sorry

end OMA.S_oeis_a384004
