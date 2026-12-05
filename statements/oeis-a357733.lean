import Mathlib

/-!
# The side lengths of Domashenko's regular hexagons

In A356047 a polyline joins the midpoints of opposite sides, its successive
links have lengths 1,2,…, the angle between neighboring links is π/3, and links
of the same parity are parallel. Alexander M. Domashenko's published
triangular-grid solution parametrizes the possible link counts as 3y−1 and 3y,
where x+y√3 is an odd positive power of 2+√3. His side-length formulas in
A357733 then give x(3y−1)/4 and x(3y+1)/4, respectively.

The two assertions below are Chai Wah Wu's conjectures of March 13, 2023.
The side lengths are indexed from 1. Index 0 supplies the zero constant
coefficient in the ordinary generating function. The denominator has
constant term 1, so clearing it gives an equivalent formal-series identity.

Sources: https://oeis.org/A357733 , https://oeis.org/A356047 , and
https://elementy.ru/problems/2606/Zmeyka_v_shestiugolnike .
-/

namespace OMA.S_oeis_a357733
open PowerSeries

def pell : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => let q := pell n; (2*q.1+3*q.2,q.1+2*q.2)

def side : ℕ → ℤ
  | 0 => 0
  | n+1 =>
    let q := pell (2*(n/2)+1)
    q.1 * (3*q.2 + (if n%2=0 then -1 else 1)) / 4

def Statement : Prop :=
  (∀ n : ℕ, 8 < n →
    side n = 208*side (n-2) - 2718*side (n-4) + 208*side (n-6) - side (n-8)) ∧
  (let z : PowerSeries ℤ := X
   mk side * ((z^2+4*z+1)*(z^2-4*z+1)*(z^2-14*z+1)*(z^2+14*z+1)) =
     z*(1+z)*(z^6+z^5+77*z^4-194*z^3+77*z^2+z+1))

theorem main : Statement := by sorry

end OMA.S_oeis_a357733
