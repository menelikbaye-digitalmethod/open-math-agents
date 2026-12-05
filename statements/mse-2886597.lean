import Mathlib

/-!
# Square deficiency of the non-Euler factor of an odd perfect number

Source: https://math.stackexchange.com/questions/2886597
Credit: @SantaDemolisher
-/

namespace OMA.S_mse_2886597

/-- The deficiency is twice the number minus the sum of all its positive divisors. -/
def deficiency (a : ℕ) : ℤ :=
  2 * (a : ℤ) - (↑(∑ d ∈ a.divisors, d) : ℤ)

/-- For an odd perfect number in Euler form, does a square deficiency of
the non-Euler factor force the Euler prime to occur to the first power? -/
theorem main :
    ∀ q k n : ℕ, q.Prime → q.Coprime n → q ≡ 1 [MOD 4] → k ≡ 1 [MOD 4] →
      Odd (q ^ k * n ^ 2) → (q ^ k * n ^ 2).Perfect →
      IsSquare (deficiency (n ^ 2)) → k = 1 := by
  sorry

end OMA.S_mse_2886597
