import Mathlib

/-!
# A176014: (3+sqrt(21))/6 as the growth rate of Collatz stopping-time classes

Source: https://oeis.org/A176014
Credit: @Jakeybakeypants

The entry is the decimal expansion of (3+sqrt(21))/6 = 1.26376261582597...
Comments section:
  It is conjectured that this is lim_{k->infinity} A005186(k+1)/A005186(k),
  i.e., the asymptotic growth rate of the number of numbers with the same total
  stopping time in the Collatz iteration.
A005186(n) (offset 0) is the number of integers m which take n steps to reach 1
in the 3x+1 problem: 1, 1, 1, 1, 1, 2, 2, 4, 4, 6, ... For example
A005186(7) = 4, the four numbers being 3, 20, 21 and 128.

Formalization.
* `collatz m` is one step of the 3x+1 map: m/2 for even m, 3m+1 for odd m.
* `a n` is A005186(n): the number of positive integers m whose trajectory first
  reaches 1 after exactly n steps. The set is finite (every such m is at most
  2^n) and contains 2^n, so `a n` is positive and the ratios are well defined.
* `main`: a(k+1)/a(k) tends to (3+sqrt(21))/6.
-/

namespace OMA.S_oeis_a176014

open Filter

/-- One step of the 3x+1 map. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- A005186(n): the number of positive integers reaching 1 for the first time
after exactly `n` steps. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 0 < m ∧ collatz^[n] m = 1 ∧ ∀ k : ℕ, k < n → collatz^[k] m ≠ 1}

theorem main :
    Tendsto (fun k : ℕ => (a (k + 1) : ℝ) / (a k : ℝ)) atTop
      (nhds ((3 + Real.sqrt 21) / 6)) := by
  sorry

end OMA.S_oeis_a176014
