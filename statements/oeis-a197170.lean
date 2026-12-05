import Mathlib

/-!
# A197170: existence of a real quadratic field for every n

Source: https://oeis.org/A197170
Credit: @max-otc

Claim: for every n ≥ 2 there is a squarefree k > 1 whose real quadratic field Q(sqrt k) has fundamental unit with gcd(k, y) = n.
Conventions: the unit is (x + y sqrt k)/2 with x^2 - k y^2 = ±4 and x, y > 0, taking y minimal (hence the unit is minimal).
For k ≡ 1 mod 4 the sqrt k-coefficient is y. Otherwise x, y are even and the coefficient is y/2.
The offset is 2 as in the OEIS entry.
Not stated here: the minimality of k (the sequence values themselves).
-/

namespace OMA.S_oeis_a197170

/-- `(x, y)` is the minimal positive solution of x^2 - k y^2 = ±4, giving the fundamental unit (x + y √k)/2. -/
def IsFund (k x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧
  ((x : ℤ) ^ 2 - (k : ℤ) * (y : ℤ) ^ 2 = 4 ∨ (x : ℤ) ^ 2 - (k : ℤ) * (y : ℤ) ^ 2 = -4) ∧
  ∀ x' y' : ℕ, 0 < x' → 0 < y' →
    ((x' : ℤ) ^ 2 - (k : ℤ) * (y' : ℤ) ^ 2 = 4 ∨ (x' : ℤ) ^ 2 - (k : ℤ) * (y' : ℤ) ^ 2 = -4) →
    y ≤ y'

/-- The coefficient of √k in the fundamental unit. -/
def coef (k y : ℕ) : ℕ := if k % 4 = 1 then y else y / 2

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k x y : ℕ, 1 < k ∧ Squarefree k ∧ IsFund k x y ∧
    Nat.gcd k (coef k y) = n := by
  sorry

end OMA.S_oeis_a197170
