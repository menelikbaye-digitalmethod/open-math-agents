import Mathlib

/-!
# The lower-part kernel equation for three-quadrant walks

Kilian Raschel and Amélie Trotignon, *On walks avoiding a quadrant*,
Lemma 1, equation (13).
https://arxiv.org/abs/1807.08610

The four flags select the NE and SW moves and the two reflection pairs
E/N and W/S. Walk counts start at the origin and vanish in the forbidden
quadrant. The identity is stated coefficientwise after cancelling xy
and clearing the denominator two. The first equality is the constant
term in t and the second supplies every positive-degree coefficient.
-/

namespace OMA.S_arxiv_1807_08610

structure Steps where
  ne : Bool
  sw : Bool
  en : Bool
  ws : Bool

def flag (b : Bool) : ℤ := if b then 1 else 0

def walks (S : Steps) : ℕ → ℤ → ℤ → ℤ
  | 0, x, y => if x = 0 ∧ y = 0 then 1 else 0
  | n + 1, x, y => if x < 0 ∧ y < 0 then 0 else
      flag S.ne * walks S n (x-1) (y-1) + flag S.sw * walks S n (x+1) (y+1) +
      flag S.en * (walks S n (x-1) y + walks S n x (y-1)) +
      flag S.ws * (walks S n (x+1) y + walks S n x (y+1))

def lower (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ := if 0 ≤ x ∧ y < x then f x y else 0
def diag (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ := if 0 ≤ x ∧ x = y then f x y else 0
def axis (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ := if x = 0 ∧ y < 0 then f x y else 0
def origin (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ := if x = 0 ∧ y = 0 then f 0 0 else 0

theorem main : ∀ (S : Steps) (x y : ℤ),
    (2 * lower (walks S 0) x y + diag (walks S 0) x y =
      if x = 0 ∧ y = 0 then 1 else 0) ∧
    ∀ n : ℕ, let f := walks S n
      2 * lower (walks S (n+1)) x y + diag (walks S (n+1)) x y =
        flag S.ne * (2 * lower f (x-1) (y-1) + diag f (x-1) (y-1)) +
        flag S.sw * (2 * lower f (x+1) (y+1) + diag f (x+1) (y+1) -
          2 * axis f (x+1) (y+1) - origin f (x+1) (y+1)) +
        2 * flag S.en * (lower f (x-1) y + lower f x (y-1) + diag f (x-1) y) +
        2 * flag S.ws * (lower f (x+1) y + lower f x (y+1) + diag f x (y+1) -
          axis f (x+1) y) := by
  sorry

end OMA.S_arxiv_1807_08610
