import Mathlib

/-! # A195557: numerators of Pythagorean approximations to 1/3
Source: https://oeis.org/A195557
Algorithm: https://oeis.org/A195556
Credit: @jaredwilder

The continued fraction of (1 + sqrt 10)/3 is [1;2,1,1,2,1,1,...].
Three successive convergents are grouped together. Each block advances by
three usual continuant steps with partial quotients 1,2,1, starting from
(1/1,3/2,4/3). The source takes the reduced numerator of (p²-q²)/(2pq).
Index n is the OEIS index n+1. The recurrence and empirical generating
function are both stated, clearing the latter's denominator and shifting
the offset by one.
-/
namespace OMA.S_oeis_a195557
abbrev Pair := ℤ × ℤ
def add (u v : Pair) : Pair := (u.1+v.1,u.2+v.2)
def twice (u : Pair) : Pair := (2*u.1,2*u.2)
def block : ℕ → Pair × Pair × Pair
  | 0 => ((1,1),(3,2),(4,3))
  | n+1 =>
    let z := block n
    let u := add z.2.1 z.2.2
    let v := add (twice u) z.2.2
    (u,v,add u v)
def conv (n : ℕ) : Pair :=
  let z := block (n/3)
  if n%3=0 then z.1 else if n%3=1 then z.2.1 else z.2.2
def a (n : ℕ) : ℤ :=
  let z := conv n
  (((z.1:ℚ)^2-(z.2:ℚ)^2)/(2*(z.1:ℚ)*(z.2:ℚ))).num
open PowerSeries in
theorem main :
    (∀ n : ℕ, a (n+9) = 37*a (n+6)+37*a (n+3)-a n) ∧
    ((1-37*X^3-37*X^6+X^9) * mk a : ℤ⟦X⟧) =
      -X*(X^7-X^6-42*X^4+30*X^3-12*X^2-7*X-5) := by
  sorry
end OMA.S_oeis_a195557
