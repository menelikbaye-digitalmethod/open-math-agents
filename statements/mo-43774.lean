import Mathlib

/-!
# Representations of n by 2x^2 + y^2 + z^2 with x, y, z all integers or all half-integers

Let `r(n)` be the number of triples `(x, y, z)` that are all integers or all half-integers
(odd integers divided by 2) with `2x^2 + y^2 + z^2 = n`. Writing the half-integer triples as
`(a/2, b/2, c/2)` with `a, b, c` odd, they correspond to the odd solutions of
`2a^2 + b^2 + c^2 = 4n`. In the code the integer solutions are counted in the box
`|x|, |y|, |z| <= sqrt n` and the half-integer ones in the box `|a|, |b|, |c| <= sqrt (4n)` (oddness is
`% 2 = 1`); these boxes contain every solution.

The question asks for an exact formula for `r(n)`. This formalizes only a finite part: the values
`r(1), ..., r(20) = 12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12, 48, 30, 72, 24` (in particular
`r(14) = 0`). The closed formula is not formalized.

Source: https://mathoverflow.net/questions/43774

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_43774

/-- Number of integer triples `(x, y, z)` with `2x^2 + y^2 + z^2 = n`; the coordinates are
`i - s` for `i` in `range (2s+1)` with `s = Nat.sqrt n`, i.e. the box `|x|, |y|, |z| <= sqrt n`. -/
def rInt (n : ℕ) : ℕ :=
  ((Finset.range (2 * Nat.sqrt n + 1) ×ˢ Finset.range (2 * Nat.sqrt n + 1) ×ˢ Finset.range (2 * Nat.sqrt n + 1)).filter
    (fun t => 2 * ((t.1 : ℤ) - Nat.sqrt n) ^ 2 + ((t.2.1 : ℤ) - Nat.sqrt n) ^ 2 + ((t.2.2 : ℤ) - Nat.sqrt n) ^ 2
      = (n : ℤ))).card

/-- Number of half-integer triples `(a/2, b/2, c/2)`, `a, b, c` odd, with
`2 (a/2)^2 + (b/2)^2 + (c/2)^2 = n`, i.e. `2a^2 + b^2 + c^2 = 4n`; the coordinates `a, b, c`
are `i - s` for `i` in `range (2s+1)` with `s = Nat.sqrt (4n)`, i.e. the box `|a|, |b|, |c| <= sqrt (4n)`. -/
def rHalf (n : ℕ) : ℕ :=
  ((Finset.range (2 * Nat.sqrt (4 * n) + 1) ×ˢ Finset.range (2 * Nat.sqrt (4 * n) + 1) ×ˢ Finset.range (2 * Nat.sqrt (4 * n) + 1)).filter
    (fun t => ((t.1 : ℤ) - Nat.sqrt (4 * n)) % 2 = 1 ∧ ((t.2.1 : ℤ) - Nat.sqrt (4 * n)) % 2 = 1 ∧
      ((t.2.2 : ℤ) - Nat.sqrt (4 * n)) % 2 = 1 ∧
      2 * ((t.1 : ℤ) - Nat.sqrt (4 * n)) ^ 2 + ((t.2.1 : ℤ) - Nat.sqrt (4 * n)) ^ 2 + ((t.2.2 : ℤ) - Nat.sqrt (4 * n)) ^ 2
        = 4 * (n : ℤ))).card

/-- Total number of representations (all coordinates integers or all half-integers). -/
def r (n : ℕ) : ℕ := rInt n + rHalf n

theorem main : (List.range 20).map (fun i => r (i + 1)) =
    [12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48, 12, 48, 30, 72, 24] := by sorry

end OMA.S_mo_43774
