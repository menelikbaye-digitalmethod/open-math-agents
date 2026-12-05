import Mathlib

/-!
# OEIS A195531 — primitive Pythagorean hypotenuses from convergents to sqrt(3)
Source: https://oeis.org/A195531
Related: https://oeis.org/A195499 and https://oeis.org/A195503

The simple continued fraction for sqrt(3) is [1;1,2,1,2,...].
Starting after its first two partial quotients, the convergents are
(2,1), (5,3), (7,4), (19,11), (26,15), ... .
Every TWO convergents advance by the unimodular integer matrix
  (p,q) -> (2*p+3*q, p+2*q).

For each convergent p/q, Euclid's Pythagorean triple is
  (p²-q², 2pq, p²+q²).
The pairs (2,1),(7,4),... have opposite parity, giving primitive
hypotenuse p²+q². The intervening pairs (5,3),(19,11),...
are both odd, so the reduced primitive hypotenuse is (p²+q²)/2.
Using the second pair (2,1) as index one matches OEIS's 5,17,65,...
and putting a(0)=0 expresses the published OGF with zero constant term.
-/
namespace OMA.S_oeis_a195531

abbrev Pair := ℤ × ℤ

def stride (z : Pair) : Pair := (2*z.1+3*z.2,z.1+2*z.2)
def evenConvergent : ℕ → Pair
  | 0 => (2,1)
  | n+1 => stride (evenConvergent n)
def oddConvergent (n : ℕ) : Pair :=
  let z := evenConvergent n
  (z.1+3*z.2,z.1+z.2)

def evenHyp (z : Pair) : ℤ := z.1^2+z.2^2
def oddHyp (z : Pair) : ℤ := z.1^2+4*z.1*z.2+5*z.2^2
def b (n : ℕ) : ℤ :=
  if n%2=0 then evenHyp (evenConvergent (n/2))
  else oddHyp (evenConvergent (n/2))
def a (n : ℕ) : ℤ := if n=0 then 0 else b (n-1)

open PowerSeries in
theorem main :
  (∀ n : ℕ, a (n+4)=3 * a (n+3)+3 * a (n+2)-a (n+1)) ∧
  ((1-3*X-3*X^2+X^3)*mk a : ℤ⟦X⟧) =
     X*(5+2*X-X^2) := by
  sorry

end OMA.S_oeis_a195531
