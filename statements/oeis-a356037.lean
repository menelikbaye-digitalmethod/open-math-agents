import Mathlib

/-!
# A356037: Conjecturally, a(n) is the smallest number m such that every natural number is a sum of at most m n-simplex numbers.

Source: https://oeis.org/A356037
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A356037 (Mohammed Yaseen, Jul 24 2022), Pollock
conjecture a(3) = 5 quoted in the comment: Pollock conjectures that a(3) = 5.

Conventions:
* The sequence has offset 1 (data 1, 3, 5, 8, 10, 13, 15, 15, 19, 25, ...).
* The 3-simplex numbers are binomial(k,3), k >= 3; allowing every k >= 0 adds only the value 0, so
  `a sum of at most m 3-simplex numbers` is a sum of exactly m values `Nat.choose (x i) 3` with x
  : Fin m -> ℕ. a(3) is the least m such that every natural number is such a sum (`IsLeast`).
-/

namespace OMA.S_oeis_a356037

/-- Every natural number is a sum of at most m numbers binomial(k,3). -/
def Enough (m : ℕ) : Prop := ∀ N : ℕ, ∃ x : Fin m → ℕ, ∑ i, (x i).choose 3 = N

/-- The conjecture recorded in A356037. -/
theorem main : IsLeast {m : ℕ | Enough m} 5 := by
  sorry

end OMA.S_oeis_a356037
