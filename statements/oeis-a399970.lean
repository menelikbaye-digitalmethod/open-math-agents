import Mathlib

/-!
# Regularity of integral Diophantine quadruples

Source: Tomohiro Yamada, OEIS A399970, https://oeis.org/A399970 (CC BY-SA 4.0).
Credit: @alecdibble
The same largest-element formulation is Conjecture 2.1 in Andrej Dujella's
survey at https://web.math.pmf.unizg.hr/~duje/quint.html.

The quadruple is sorted so that its fourth entry is the largest. The square
roots in the regular extension formula are the nonnegative integer square
roots of exact squares.
-/

namespace OMA.S_oeis_a399970

/-- Four strictly increasing positive integers whose six pair products, increased by one, are squares. -/
def IsDiophantineQuadruple (a b c d : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ c < d ∧
  IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (a * d + 1) ∧
  IsSquare (b * c + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1)

/-- The largest element in the regular extension of a Diophantine triple. -/
def regularExtension (a b c : ℕ) : ℕ :=
  a + b + c + 2 * a * b * c +
    2 * Nat.sqrt (a * b + 1) * Nat.sqrt (a * c + 1) * Nat.sqrt (b * c + 1)

/-- The Arkin–Hoggatt–Straus conjecture that every integral Diophantine quadruple is regular. -/
theorem main : ∀ a b c d : ℕ, IsDiophantineQuadruple a b c d → d = regularExtension a b c := by
  sorry

end OMA.S_oeis_a399970
