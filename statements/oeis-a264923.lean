import Mathlib

/-!
# OEIS A264923

Source: https://oeis.org/A264923

A264923: Expansion of g.f. 1 / Product_{n>=0} (1 - x^(n+3))^((n+1)*(n+2)/2!).

Conjecture (comment in the entry): Number of partitions of n objects of 3 colors, where each part
must contain at least one of each color. [Conjecture - see comment by Franklin T. Adams-Watters
in A052847].

Formalization notes.
* Offset 0; data 1, 0, 0, 1, 3, 6, 11, 18, 33, 57, 105, ...
* `a n` is the coefficient of `x^n` in the g.f., taken over `ℚ`. The factor with index `j` is
  `(1 - x^(j+3))^(-(j+1)(j+2)/2)`, which is `1 + O(x^(j+3))`, so only the factors with `j < n`
  can affect the coefficient of `x^n`; `a n` uses exactly those factors. The exponent
  `(j+1)*(j+2)/2` is an exact natural number division.
* A part made of objects of 3 colors is recorded by its color counts `(r, g, b)`; it contains at
  least one object of each color when `r, g, b ≥ 1`, and its size is `r + g + b`. A partition of
  `n` objects of 3 colors into such parts is a multiset of such triples whose sizes add up to `n`.
  `count n` is the number of these multisets.
* The conjecture: `count n = a n` for every `n ≥ 0`.
-/

namespace OMA.S_oeis_a264923

open PowerSeries

/-- Coefficient of `x^n` in `1 / Product_{j>=0} (1 - x^(j+3))^((j+1)*(j+2)/2)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (∏ j ∈ Finset.range n, ((1 - X ^ (j + 3) : ℚ⟦X⟧)⁻¹) ^ ((j + 1) * (j + 2) / 2))

/-- A part with color counts `(r, g, b)` that contains at least one object of each color. -/
def IsPart (t : ℕ × ℕ × ℕ) : Prop := 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2

/-- Number of objects in the part with color counts `(r, g, b)`. -/
def size (t : ℕ × ℕ × ℕ) : ℕ := t.1 + t.2.1 + t.2.2

/-- Number of partitions of `n` objects of 3 colors in which every part contains at least one
object of each color. -/
noncomputable def count (n : ℕ) : ℕ :=
  Set.ncard {s : Multiset (ℕ × ℕ × ℕ) | (∀ t ∈ s, IsPart t) ∧ (s.map size).sum = n}

theorem main : ∀ n : ℕ, (count n : ℚ) = a n := by
  sorry

end OMA.S_oeis_a264923
