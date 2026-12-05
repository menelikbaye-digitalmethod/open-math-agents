import Mathlib

/-!
# A299900: Coordination sequence for 'ftu' 3D tiling with respect to second type of node.

Source: https://oeis.org/A299900

Conjecture (Sloane, 2021): A(x) = P(x)/Q(x); for n >= 5,
a(n) = (11/7)*n^2 + b(n mod 12)*n + c(n mod 1008).
The coefficients P, Q, b and c are not reproduced here.

Scope: this file checks the 47 listed initial terms, n = 0..46.
The coordination definition is not included.

Conventions: offset 0.
-/

namespace OMA.S_oeis_a299900

/-- Listed initial terms, n = 0..46. -/
def terms : List ℕ :=
  [1, 4, 7, 12, 24, 38, 50, 68, 94, 122, 153, 187, 223, 260, 293, 331, 382, 438,
   500, 569, 628, 678, 737, 800, 870, 958, 1051, 1141, 1227, 1303, 1382, 1475,
   1568, 1672, 1797, 1914, 2023, 2135, 2236, 2343, 2471, 2597, 2731, 2885, 3026,
   3156, 3296]

/-- `a n` is the `n`-th listed term (offset 0). -/
def a (n : ℕ) : ℕ := terms.getD n 0

/-- `a(n)` equals the listed term for `n = 0..46`. -/
theorem main : (List.range 47).map a = terms := by
  sorry

end OMA.S_oeis_a299900
