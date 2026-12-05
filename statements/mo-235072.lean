import Mathlib

/-!
# Recursive functional equations for Conway's box function on dyadics

Source: https://mathoverflow.net/questions/235072
Credit: @marcusbuffett
-/

namespace OMA.S_mo_235072

abbrev Frac := ℤ × ℤ

def mediant (u v : Frac) : Frac := (u.1 + v.1, u.2 + v.2)

/-- A binary path through repeated midpoint bisection. Its midpoint is a
dyadic in the open unit interval. -/
def dyadic : List Bool → ℚ
  | [] => 1/2
  | false :: w => dyadic w / 2
  | true :: w => (1 + dyadic w) / 2

/-- Follow the same path through the Stern–Brocot tree between zero and
one, bisecting by mediants instead of arithmetic midpoints. -/
def descend : List Bool → Frac → Frac → Frac
  | [], u, v => mediant u v
  | false :: w, u, v => descend w u (mediant u v)
  | true :: w, u, v => descend w (mediant u v) v

def value (u : Frac) : ℚ := u.1 / u.2

def box (w : List Bool) : ℚ := value (descend w (0,1) (1,1))

/-- On dyadics, prepending a binary digit gives the two fractional-linear
recurrences. Every interior dyadic has exactly one midpoint address.
The values at the two endpoints are the original boundaries zero and one. -/
theorem main :
    box [] = 1/2 ∧
    (∀ w, box (false :: w) = box w / (1 + box w)) ∧
    (∀ w, box (true :: w) = 1 / (2 - box w)) ∧
    Function.Injective dyadic ∧
    (∀ n k : ℕ, k < 2^n → ∃ w, dyadic w = ((2*k+1 : ℕ) : ℚ) / 2^(n+1)) := by
  sorry

end OMA.S_mo_235072
