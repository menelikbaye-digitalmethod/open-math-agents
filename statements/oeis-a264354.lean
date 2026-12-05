import Mathlib

/-!
# OEIS A264354: at most two classes of proper solutions of x^2 - D y^2 = 8 for even nonsquare D

Source: https://oeis.org/A264354
Credit: Sudharsan Rajendiran

A264354 lists the even nonsquare `D` for which the Pell equation `x^2 - D y^2 = +8` has proper
solutions (`gcd(x, y) = 1`). Wolfdieter Lang (Nov 2015) writes that it is conjectured that there are
no more than two classes of proper solutions for these `D`.

Conventions: classes are those of Nagell (Introduction to Number Theory, cited in the entry), as used in the
entry: two solutions `(x, y)` and `(x', y')` of `x^2 - D y^2 = N` are in the same class iff
`x x' - D y y'` and `x y' - y x'` are both divisible by `N` (here `N = 8`); in particular `(x, y)` and
`(-x, -y)` are always in the same class. At most two classes means: among any three proper solutions,
two lie in the same class. For `D` without proper solutions the claim is vacuous.
-/

namespace OMA.S_oeis_a264354

/-- `(x, y)` is a proper solution of `x^2 - D y^2 = 8`. -/
def ProperSol (D : ℤ) (s : ℤ × ℤ) : Prop :=
  s.1 ^ 2 - D * s.2 ^ 2 = 8 ∧ Int.gcd s.1 s.2 = 1

/-- Nagell's class relation for solutions of `x^2 - D y^2 = 8`. -/
def SameClass (D : ℤ) (s t : ℤ × ℤ) : Prop :=
  (8 : ℤ) ∣ s.1 * t.1 - D * s.2 * t.2 ∧ (8 : ℤ) ∣ s.1 * t.2 - s.2 * t.1

theorem main :
    ∀ D : ℤ, 0 < D → Even D → ¬ IsSquare D →
      ∀ s : Fin 3 → ℤ × ℤ, (∀ i, ProperSol D (s i)) →
        ∃ i j : Fin 3, i ≠ j ∧ SameClass D (s i) (s j) := by
  sorry

end OMA.S_oeis_a264354
