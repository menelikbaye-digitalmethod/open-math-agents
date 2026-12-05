import Mathlib

namespace OMA.S_mo_287040

/-- The integer triples representing `n²` by `x² + y² + 2z²`. -/
def Representations (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  { v | (n : ℤ) ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + 2 * v.2.2 ^ 2 }

/-- The product in the MathOverflow post, with prime exponents from `Nat.factorization`.
Mathlib's `ZMod.χ₈'` agrees with the Legendre symbol `(-2/p)` at each odd prime. -/
def claimedCount (n : ℕ) : ℚ :=
  (if n.factorization 2 = 0 then 1 else 3) *
    ∏ p ∈ n.primeFactors.erase 2,
      (((p : ℚ) ^ (n.factorization p + 1) - 1) / ((p : ℚ) - 1) -
        (ZMod.χ₈' (p : ZMod 8) : ℚ) *
          (((p : ℚ) ^ n.factorization p - 1) / ((p : ℚ) - 1)))

/-- MathOverflow 287040 (https://mathoverflow.net/questions/287040) quotes Cooper and Lam
(https://doi.org/10.1016/j.jnt.2012.08.020). This statement uses the post's displayed formula
for all positive `n` and counts ordered, signed triples. -/
theorem main : ∀ n : ℕ, 0 < n → (Nat.card (Representations n) : ℚ) = claimedCount n := by
  sorry

end OMA.S_mo_287040
