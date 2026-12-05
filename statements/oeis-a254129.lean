import Mathlib

/-!
# OEIS A254129: closed knight paths on an unbounded chessboard

Source: https://oeis.org/A254129
Credit: Sudharsan Rajendiran

A254129(n) is the number of 2n-move closed knight paths on an unbounded chessboard from a given
square to the same square (offset 0). Vaclav Kotesovec (Jan 2015) conjectured a P-recursive
recurrence of order 3 relating `a(n)`, `a(n-1)`, `a(n-2)`, `a(n-3)`; Doron Zeilberger (Mar 2019)
reports that it is true (computer-generated certificate). We state that recurrence for all `n ≥ 3`,
as an identity over `ℤ`.

Conventions: a path of `2n` moves is a word `w : Fin (2 * n) → Fin 8` of knight moves; it is closed
when the sum of the corresponding displacement vectors in `ℤ × ℤ` is zero.
-/

namespace OMA.S_oeis_a254129

/-- The eight knight moves as displacement vectors. -/
def move : Fin 8 → ℤ × ℤ :=
  ![(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]

/-- A254129(n): the number of closed knight walks with `2n` moves. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin (2 * n) → Fin 8 => ∑ i, move (w i) = 0)).card

/-- Kotesovec's recurrence, for all `n ≥ 3`. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      3*(n : ℤ)^2*(3*(n : ℤ)-2)*(3*(n : ℤ)-1)*(4*(n : ℤ)-3)*(4*(n : ℤ)-1)*(58625*(n : ℤ)^6 - 574525*(n : ℤ)^5 + 2317575*(n : ℤ)^4 - 4929815*(n : ℤ)^3 + 5836090*(n : ℤ)^2 - 3647730*(n : ℤ) + 940788)*(a n : ℤ) =
      4*(563444875*(n : ℤ)^12 - 7212094400*(n : ℤ)^11 + 40894216825*(n : ℤ)^10 - 135653664390*(n : ℤ)^9 + 292742658975*(n : ℤ)^8 - 432166599360*(n : ℤ)^7 + 446527351283*(n : ℤ)^6 - 324481592710*(n : ℤ)^5 + 164046706898*(n : ℤ)^4 - 56035458036*(n : ℤ)^3 + 12203976528*(n : ℤ)^2 - 1507156200*(n : ℤ) + 78246000)*(a (n - 1) : ℤ) - 64*((n : ℤ)-1)*(2*(n : ℤ)-3)^2*(167726125*(n : ℤ)^9 - 1643716025*(n : ℤ)^8 + 6735239425*(n : ℤ)^7 - 15048594215*(n : ℤ)^6 + 20072439970*(n : ℤ)^5 - 16473493280*(n : ℤ)^4 + 8273936628*(n : ℤ)^3 - 2437948332*(n : ℤ)^2 + 377982648*(n : ℤ) - 22556880)*(a (n - 2) : ℤ) + 165888*((n : ℤ)-2)*((n : ℤ)-1)*(2*(n : ℤ) - 5)^2*(2*(n : ℤ) - 3)^2*(58625*(n : ℤ)^6 - 222775*(n : ℤ)^5 + 324325*(n : ℤ)^4 - 232265*(n : ℤ)^3 + 86220*(n : ℤ)^2 - 15570*(n : ℤ) + 1008)*(a (n - 3) : ℤ) := by
  sorry

end OMA.S_oeis_a254129
