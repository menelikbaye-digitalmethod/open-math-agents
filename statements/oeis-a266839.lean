import Mathlib

/-!
# A266839: Decimal representation of the n-th iteration of the 'Rule 67' elementary cellular automaton starting with a single ON (black) cell.

Status: false as stated (Karl V. Keller, Jr.'s odd-index formula, claimed for odd n > 2, fails at n = 3: a(3) = 97, while 2*4^3 - 61*8^1/16 - 1 = 193/2; it holds for odd n >= 5), kept as the target of a disproof. Colin Barker's recurrence and generating function and Keller's even-index formula agree with the automaton.

Source: https://oeis.org/A266839

Conjectures listed in the entry, stated below as one conjunction:
* Colin Barker, Jan 05 2016 and Apr 18 2019: a(n) = 25*a(n-2) - 152*a(n-4) + 128*a(n-6) for n > 9.
* Colin Barker, Jan 05 2016 and Apr 18 2019: G.f.: (1 + 4*x - 15*x^2 - 3*x^3 - 6*x^4 - 14*x^5 - 172*x^6 - 28*x^7 + 192*x^8 - 64*x^9) / ((1-x)*(1+x)*(1-4*x)*(1+4*x)*(1-8*x^2)).
* Karl V. Keller, Jr., Dec 16 2021: a(n) = 2*4^n - 61*8^floor(n/2)/16 - 1 for odd n > 2;
  a(n) = 23*8^(n/2)/16 for even n > 3.

Conventions (as in the merged statement of the sibling entry A266838): at time n the list represents sites
-n through n on the integer line, both infinite tails carry the evolving background value, and the row is
read left to right in base 2 (most significant digit first). Offset 0.
-/

namespace OMA.S_oeis_a266839

def update (l c r : Bool) : Bool :=
  (67 : ℕ).testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Each step also updates the common value on both infinite tails. -/
def background : ℕ → Bool
  | 0 => false
  | n + 1 => let b := background n; update b b b

/-- Slide a three-cell window from left to right. -/
def scan (l c : Bool) : List Bool → List Bool
  | [] => []
  | r :: rs => update l c r :: scan c r rs

/-- Sites -n through n, represented in increasing order. -/
def row : ℕ → List Bool
  | 0 => [true]
  | n + 1 =>
    let b := background n
    scan b b (row n ++ [b, b])

def a (n : ℕ) : ℕ := Nat.ofDigits 2 ((row n).map Bool.toNat).reverse

open PowerSeries in
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℚ) = 25 * a (n - 2) - 152 * a (n - 4) + 128 * a (n - 6)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2) : PowerSeries ℚ) = 1 + 4 * X - 15 * X ^ 2 - 3 * X ^ 3 - 6 * X ^ 4 - 14 * X ^ 5 - 172 * X ^ 6 - 28 * X ^ 7 + 192 * X ^ 8 - 64 * X ^ 9) ∧
    (∀ n : ℕ, 2 < n → Odd n → (a n : ℚ) = 2 * 4 ^ n - 61 * 8 ^ (⌊((n : ℚ) / 2)⌋).toNat / 16 - 1) ∧
    (∀ n : ℕ, 3 < n → Even n → (a n : ℚ) = 23 * 8 ^ (n / 2) / 16) := by
  sorry

end OMA.S_oeis_a266839
