import Mathlib

/-!
# Sum of two prime powers equals a third

Source: https://mathoverflow.net/questions/508114
Credit: @JeremyDevs

Question (MathOverflow 508114, 2026). Are there infinitely many primitive solutions to the
equation `x + y = z` where `x, y, z` are all prime powers? (This would follow from the infinitude
of prime gaps of size not exceeding 4.)

`main` states the affirmative answer.

Conventions:
* A prime power is `IsPrimePow` (a positive power of a prime, so `1` is excluded); a solution is
  primitive if `gcd(x, y) = 1`.
-/

namespace OMA.S_mo_508114

/-- There are infinitely many coprime pairs of prime powers whose sum is a prime power. -/
theorem main : {t : ℕ × ℕ × ℕ | IsPrimePow t.1 ∧ IsPrimePow t.2.1 ∧ IsPrimePow t.2.2 ∧
    t.1 + t.2.1 = t.2.2 ∧ Nat.gcd t.1 t.2.1 = 1}.Infinite := by
  sorry

end OMA.S_mo_508114
