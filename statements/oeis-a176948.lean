import Mathlib

/-!
# A176948: a(n) is the smallest solution x to A176774(x)=n; a(n)=0 if this equation has no solution.

Source: https://oeis.org/A176948
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A176948 (Vladimir Shevelev, Apr 29 2010): Conjecture:
For every n >= 4, except for n=6, there exists an n-gonal number N which is not k-gonal for 3 <= k
< n.

Conventions:
* The sequence has offset 3 (data 3, 4, 5, 0, 7, 8, 24, 27, 11, 33, 13, 14, ...).
* The k-gonal numbers are ((k-2)*m^2 - (k-4)*m)/2 for m = 1, 2, 3, ...; `Gonal k N` writes this in
  `ℤ` without division as 2*N = (k-2)*m^2 - (k-4)*m with m >= 1.
-/

namespace OMA.S_oeis_a176948

/-- N is a k-gonal number. -/
def Gonal (k N : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ 2 * (N : ℤ) = ((k : ℤ) - 2) * (m : ℤ) ^ 2 - ((k : ℤ) - 4) * (m : ℤ)

/-- The conjecture recorded in A176948. -/
theorem main : ∀ n : ℕ, 4 ≤ n → n ≠ 6 → ∃ N : ℕ, Gonal n N ∧ ∀ k : ℕ, 3 ≤ k → k < n → ¬ Gonal k N := by
  sorry

end OMA.S_oeis_a176948
