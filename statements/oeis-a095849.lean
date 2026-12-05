import Mathlib

/-!
# OEIS A095849: numbers where sigma_k(j) is a record for all real k

Source: https://oeis.org/A095849
Credit: @max-otc

Conjecture (J. Lowell): a positive integer is in A095849 iff it is in both A002182 (highly composite) and A095848 (deeply composite).
Conventions: n ranges over positive integers (offset 1). sigma_k(n) = sum of d^k over divisors d of n, with k real (real powers).
A095848 is formalised as: there is a real K such that for every k ≤ K, sigma_k(n) is a strict record.
Not stated here: nothing vague is omitted.
-/

namespace OMA.S_oeis_a095849

/-- sigma_k(n) = sum of the k-th powers of the divisors of n, for real k. -/
noncomputable def sigmaR (k : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ) ^ k

/-- n is a strict record of sigma_k among positive integers. -/
def IsRec (k : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → sigmaR k m < sigmaR k n

/-- A095849: sigma_k(n) is a record for all real k. -/
def A095849 (n : ℕ) : Prop := ∀ k : ℝ, IsRec k n

/-- A002182: highly composite numbers (record of number of divisors). -/
def A002182 (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card

/-- A095848: sigma_k(n) is a record for all sufficiently low k. -/
def A095848 (n : ℕ) : Prop := ∃ K : ℝ, ∀ k : ℝ, k ≤ K → IsRec k n

theorem main : ∀ n : ℕ, 0 < n → (A095849 n ↔ (A002182 n ∧ A095848 n)) := by
  sorry

end OMA.S_oeis_a095849
