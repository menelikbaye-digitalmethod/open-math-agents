import Mathlib

/-!
# A227083: a(n) > 0 for all n > 4

Source: https://oeis.org/A227083
Credit: @max-otc

Claim: every n > 4 can be written as a + b/2 with a, b terms of A008407 (the minimal diameter of an admissible n-tuple), excluding the term A008407(1) = 0.
Conventions: A008407 has offset 1, so s 1 = 0, s 2 = 2, s 3 = 6, ... The OEIS data (a(3) = 1) and the comment ('j > 1 and k > 1') show that index 1 is excluded, so we take indices j, k ≥ 2.
The condition a + b/2 = n is written as 2 * s j + s k = 2 * n, which avoids division in ℕ.
Not stated here: the exact counting function a(n); only its positivity for n > 4 is stated.
-/

namespace OMA.S_oeis_a227083

/-- A finite set of naturals is admissible if for every prime p it misses some residue class mod p. -/
def Admissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ x ∈ S, x % p ≠ r % p

/-- A008407: the least d such that some admissible set of n integers lies in [0, d]. -/
noncomputable def s (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range (d + 1) ∧ S.card = n ∧ Admissible S}

theorem main : ∀ n : ℕ, 4 < n → ∃ j k : ℕ, 2 ≤ j ∧ 2 ≤ k ∧ 2 * s j + s k = 2 * n := by
  sorry

end OMA.S_oeis_a227083
