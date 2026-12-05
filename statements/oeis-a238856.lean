import Mathlib

/-!
# OEIS A238856: digits of the largest right-truncatable reversible prime in base n

Source: https://oeis.org/A238856
Credit: Sudharsan Rajendiran

In base b, a number is a right-truncatable reversible prime (A238850, A238854) iff it is prime, its
base-b digit reversal is prime, and, if it has more than one digit, the prefix obtained by dropping
the least significant digit has the same properties. A238856(b) is the number of base-b digits of
the largest such prime (0 if there is none). The entry states a weak conjecture: this sequence might
be bounded. We state boundedness: there is B such that for every base b ≥ 2, every right-truncatable
reversible prime in base b has at most B base-b digits.

Conventions: the prefixes of n in base b are n / b^k for k smaller than the number of base-b digits
of n; the digit reversal of m is Nat.ofDigits b (Nat.digits b m).reverse.
-/

namespace OMA.S_oeis_a238856

/-- The base-b digit reversal of m. -/
def rev (b m : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b m).reverse

/-- n is a right-truncatable reversible prime in base b: every prefix (n itself included) is a
prime whose base-b reversal is also prime. -/
def IsRTR (b n : ℕ) : Prop :=
  0 < n ∧ ∀ k < (Nat.digits b n).length, (n / b ^ k).Prime ∧ (rev b (n / b ^ k)).Prime

theorem main : ∃ B : ℕ, ∀ b : ℕ, 2 ≤ b → ∀ n : ℕ, IsRTR b n → (Nat.digits b n).length ≤ B := by
  sorry

end OMA.S_oeis_a238856
