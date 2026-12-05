import Mathlib

/-!
# A264938: a(n) = n*(2*n-1) + floor(n/3).

Source: https://oeis.org/A264938
Credit: @xor2k

Paul Curtz (Nov 29 2015), in the comment section of A264938:
  Sequence extended to the left:
  ..., 133, 102, 76, 53, 34, 20, 9, 2, 0, 1, 6, 16, 29, 46, 68, 93, ...
  Conjecture: after 0, a(n) provides the first bisection of A264041.
  Conjecture: 2, 9, 20, 34, 53, 76, 102, 133, ... is A248121.

What is stated here: the SECOND conjecture only (the two conjectures are separate comment lines).
The first conjecture (the bisection of A264041) is not stated; the entry A264041 records the closed
formula a(n) = n*(n+1)/2 + (n mod 2)*floor((n+1)/6) for A264041 as proved in Novozhilov (2026),
and the first conjecture follows from that formula.

Conventions:
* `a` is the sequence of the entry, by its name formula, taken at every integer n (the entry is a
  two-way infinite sequence, see the comment `Sequence extended to the left` and the formula
  a(n) + a(-n) = 3*A256320(n)). The division `n / 3` on integers in Lean rounds down for the
  positive divisor 3, so it is floor(n/3) also at negative n, for example (-1) / 3 = -1.
  The left part 2, 9, 20, 34, 53, 76, 102, 133, ... is a(-1), a(-2), a(-3), ..., that is
  a(-n) = n*(2*n+1) + floor(-n/3) for n ≥ 1.
* `A248121` is A248121 by its own name, a(n) = floor(1 / (1/n - Pi^2/6 + Sum_{h=1..n} 1/h^2)),
  offset 1; the definition is the one of the statement file of oeis-a248121 (value 0 at the
  artificial index 0).
* The conjecture: A248121(n) = a(-n) for every n ≥ 1.

Numerical check: a Python copy of `a` gives 0, 1, 6, 16, 29, 46, 68, 93, 122, 156, 193, 234, 280,
329, 382, 440, 501, 566, 636, 709 for n = 0..19 (compared with DATA of A264938: identical for the
first 20 terms) and a(-1), ..., a(-20) = 2, 9, 20, 34, 53, 76, 102, 133, 168, 206, 249, 296, 346,
401, 460, 522, 589, 660, 734, 813. A Python copy of `A248121` (decimal arithmetic with 60 digits
and rigorous bounds for the tail of the series) gives the same 20 numbers for n = 1..20 (compared
with DATA of A248121: identical for the first 40 terms), and A248121(n) = a(-n) was checked for
all n from 1 to 400.
-/

namespace OMA.S_oeis_a264938

/-- A264938 at every integer index: a(n) = n*(2*n-1) + floor(n/3). -/
def a (n : ℤ) : ℤ := n * (2 * n - 1) + n / 3

/-- A248121 (offset 1): floor(1 / (1/n - Pi^2/6 + Sum_{h=1..n} 1/h^2)). -/
noncomputable def A248121 (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    ⌊1 / (1 / (n : ℝ) - Real.pi ^ 2 / 6 +
      ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2)⌋

/-- The second conjecture: the left part 2, 9, 20, 34, ... of A264938 is A248121. -/
theorem main : ∀ n : ℕ, 1 ≤ n → A248121 n = a (-(n : ℤ)) := by
  sorry

end OMA.S_oeis_a264938
