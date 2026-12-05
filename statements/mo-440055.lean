import Mathlib

/-!
# Finding limit points of $\{2^n \sqrt 2\}$

Source: https://mathoverflow.net/questions/440055
Credit: @faddat

The question: How can I find limit points of {2^n sqrt 2}, where {.} denotes the fractional part
function? ... However, it is not clear to me if {2^n sqrt 2} converge or has several limit
points.

The full set of limit points is not known (it is tied to the open problem of whether sqrt 2 is
normal in base 2). The precise claim settled here is the dichotomy the asker is unsure about:
the sequence does not converge, it has several (at least two distinct) limit points.

Modelling choices:
* The sequence is `fun n : ℕ => Int.fract (2 ^ n * Real.sqrt 2)`, a sequence of real numbers
  (`Int.fract x = x - ⌊x⌋` is the fractional part).
* A limit point of a sequence is a cluster point of the sequence along `Filter.atTop`
  (`MapClusterPt`), i.e. a real number every neighbourhood of which is visited by the sequence
  for infinitely many indices; equivalently the limit of a subsequence.
* Since the sequence is bounded, having two distinct limit points is equivalent to not being
  convergent, so the statement answers both halves of the asker's alternative.
-/

namespace OMA.S_mo_440055

/-- The sequence of fractional parts of `2 ^ n * sqrt 2` has at least two distinct limit points
(in particular it does not converge). -/
theorem main : ∃ a b : ℝ, a ≠ b ∧
    MapClusterPt a Filter.atTop (fun n : ℕ => Int.fract ((2 : ℝ) ^ n * Real.sqrt 2)) ∧
    MapClusterPt b Filter.atTop (fun n : ℕ => Int.fract ((2 : ℝ) ^ n * Real.sqrt 2)) := by
  sorry

end OMA.S_mo_440055
