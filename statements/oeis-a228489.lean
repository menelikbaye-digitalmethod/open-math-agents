import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.Periodic

/-!
# Kimberling's pure periodicity conjecture for OEIS A228489

Source: https://oeis.org/A228489 (with trace defined at https://oeis.org/A228487)

A228489 (offset 1): Period of trace(n*phi), where phi = (1+sqrt(5))/2 = golden ratio.
Data: 1, 1, 1, 1, 1, 4, 1, 1, 2, 4, 1, 1, 1, 6, 3, 1, 2, 1, 1, 10, ...

Comment (Clark Kimberling, from A228489): It is assumed that trace(n*phi) is purely periodic,
as conjectured at A228487 where trace is defined.

Trace (from A228487 and A228469). For positive integers x and y, with u(x,y) = (y, x mod y),
v(x,y) = (y, y - (x mod y)), and w(x,y) = min(u(x,y), v(x,y)), the trace of (x,y) records at
each application of w the bit 0 (`false`) if w = u and 1 (`true`) otherwise, until the second
coordinate divides the first (which ends the trace with no letter). For a positive real number r,
trace(r) is the limit of trace(p(k), q(k)) along any sequence of positive rational numbers
p(k)/q(k) converging to r.
-/

namespace OMA.S_oeis_a228489

/-- Kimberling's trace. A tied nearest remainder records zero. The division with
zero remainder ends the trace and contributes no letter. -/
def trace (x y : ℕ) : List Bool :=
  if y = 0 ∨ x % y = 0 then [] else
    decide (y - x % y < x % y) :: trace y (min (x % y) (y - x % y))
termination_by y
decreasing_by
  apply lt_of_le_of_lt (min_le_left _ _)
  apply Nat.mod_lt
  omega

/-- `HasTrace r s` holds when the infinite binary sequence `s` is the limit of `trace (p k) (q k)`
along every sequence of positive rational approximations `p k / q k` converging to `r`. -/
def HasTrace (r : ℝ) (s : ℕ → Bool) : Prop :=
  ∀ p q : ℕ → ℕ, (∀ k, 0 < p k ∧ 0 < q k) →
    Filter.Tendsto (fun k => (p k : ℝ) / (q k : ℝ)) Filter.atTop (nhds r) →
    ∀ i, ∀ᶠ k in Filter.atTop, (trace (p k) (q k))[i]? = some (s i)

/-- Kimberling's pure periodicity conjecture (OEIS A228489): for every positive integer `n`,
`trace (n * phi)` exists and is purely periodic, where `phi = (1 + sqrt 5) / 2`. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ (s : ℕ → Bool) (L : ℕ), 0 < L ∧
      HasTrace ((n : ℝ) * ((1 + Real.sqrt 5) / 2)) s ∧ Function.Periodic s L := by
  sorry

end OMA.S_oeis_a228489
