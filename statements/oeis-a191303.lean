import Mathlib

/-!
# Polynomials of half-palindromes in every digit length

For distinct bases 1 < b < c, A191279 requires the same positive
integer to have opposite k-digit expansions. `Nat.digits` returns
the canonical digits least significant first; equality after reversal
also forces both end digits to be nonzero. The input n starts at zero.

Vladimir Shevelev, OEIS A191303 (2011). Definition in OEIS A191279.
-/

namespace OMA.S_oeis_a191303

def halfPalindrome (k v : ℕ) : Prop :=
  0<v ∧ ∃ b c : ℕ, 1<b ∧ b<c ∧ (Nat.digits b v).length=k ∧
    Nat.digits c v=(Nat.digits b v).reverse

theorem main : ∀ k : ℕ, 2≤k → ∃ P : Polynomial ℚ, P.natDegree=k ∧
    ∀ n : ℕ, ∃ v : ℕ, P.eval (n:ℚ)=(v:ℚ) ∧ halfPalindrome k v := by
  sorry

end OMA.S_oeis_a191303
