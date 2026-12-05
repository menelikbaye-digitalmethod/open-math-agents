import Mathlib

/-!
# Lunnon's maximum number of shortest knight paths

The recursion counts ordered paths of exactly the specified length, using
the eight possible last moves of a knight on the integer lattice. For every
radius at least five, the designated axis-adjacent square is reachable in
that many moves, has no shorter path, and maximizes the number of shortest
paths throughout the ball.

Fred Lunnon, https://oeis.org/A242513 and https://oeis.org/A242511 .
-/

namespace OMA.S_oeis_a242513

def ways : ℕ → ℤ → ℤ → ℕ
  | 0, x, y => if x=0 ∧ y=0 then 1 else 0
  | n+1, x, y =>
    ways n (x-2) (y-1) + ways n (x-2) (y+1) +
    ways n (x-1) (y-2) + ways n (x-1) (y+2) +
    ways n (x+1) (y-2) + ways n (x+1) (y+2) +
    ways n (x+2) (y-1) + ways n (x+2) (y+1)

def Shortest (n : ℕ) (x y : ℤ) : Prop :=
  0 < ways n x y ∧ ∀ m < n, ways m x y=0

def ordinate (n : ℕ) : ℤ := ((n+1)%2 : ℕ)

def axisMax (n : ℕ) : ℕ := ways n (2*(n:ℤ)-3) (ordinate n)

theorem main : ∀ n : ℕ, 5 ≤ n →
    Shortest n (2*(n:ℤ)-3) (ordinate n) ∧
    ∀ (m : ℕ), m ≤ n → ∀ x y : ℤ, Shortest m x y → ways m x y ≤ axisMax n := by
  sorry

end OMA.S_oeis_a242513
