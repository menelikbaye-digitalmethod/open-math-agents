import Mathlib

/-!
# A375575: least frequent digit of n! (trailing zeros dropped), uniformity conjecture

Source: https://oeis.org/A375575

Credit: @max-otc

Claim: among the n with a(n) ≠ -1, the values a(n) are asymptotically uniformly distributed over the digits 0..9. That is, for each digit d, the proportion of n < N with a(n) = d among the n < N with a(n) ≠ -1 tends to 1/10 as N → ∞.
Conventions: offset 0. Only digits that occur in n! (trailing zeros removed) are candidates. a(n) = -1 if the minimum frequency is attained by more than one digit.
Not stated here: the analogy with A375348 (itself conjectural). 'Uniform' is read as natural density among the non -1 terms.
-/

namespace OMA.S_oeis_a375575

/-- Decimal digits of n! with trailing zeros removed (most significant digit last in the list). -/
def ds (n : ℕ) : List ℕ := (Nat.digits 10 (Nat.factorial n)).dropWhile (fun x => x = 0)

/-- Digits that attain the least positive frequency in the digit list of n! without trailing zeros. -/
def cands (n : ℕ) : Finset ℕ :=
  let present := (Finset.range 10).filter (fun d => 0 < (ds n).count d)
  present.filter (fun d => ∀ e ∈ present, (ds n).count d ≤ (ds n).count e)

/-- A375575: least frequent digit of n! not counting trailing zeros, or -1 if not unique. -/
def a (n : ℕ) : ℤ := if (cands n).card = 1 then ((cands n).sum id : ℕ) else -1

theorem main : ∀ d : ℕ, d < 10 →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n = (d : ℤ))).card : ℝ) /
        (((Finset.range N).filter (fun n => a n ≠ -1)).card : ℝ))
      Filter.atTop (nhds (1 / 10 : ℝ)) := by
  sorry

end OMA.S_oeis_a375575
