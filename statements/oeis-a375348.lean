import Mathlib

/-!
# OEIS A375348: mode of the digits of n! (ignoring trailing zeros), -1 if multimodal

Source: https://oeis.org/A375348
Credit: @max-otc

Claim: excluding the value -1, as n -> infinity all digits occur equally often as values of a(n).
Conventions: offset 0; a(n) is the unique most frequent digit of n! after removing trailing zeros, or -1 if several digits tie.
Formalized as: for each digit d in 0..9, among n < N with a(n) ≠ -1, the proportion with a(n) = d tends to 1/10.
Not stated here: any other reading of 'equally often' (e.g. exact equality of counts).
-/

namespace OMA.S_oeis_a375348

/-- Decimal digits of n! (least significant first) with trailing zeros removed. -/
def digitsNZ (n : ℕ) : List ℕ := (Nat.digits 10 (Nat.factorial n)).dropWhile (fun x => x = 0)

/-- Highest digit multiplicity in the list. -/
def maxCount (l : List ℕ) : ℕ := (Finset.range 10).sup (fun d => l.count d)

/-- Set of digits attaining the maximum multiplicity. -/
def modes (l : List ℕ) : Finset ℕ := (Finset.range 10).filter (fun d => l.count d = maxCount l)

/-- A375348: mode of the digits of n! without trailing zeros, -1 if multimodal. -/
def a (n : ℕ) : ℤ :=
  if (modes (digitsNZ n)).card = 1 then ((modes (digitsNZ n)).sum (fun d => (d : ℤ))) else -1

/-- Among terms different from -1, every digit occurs with asymptotic proportion 1/10. -/
theorem main : ∀ d : ℕ, d < 10 →
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n = (d : ℤ))).card : ℝ) /
        (((Finset.range N).filter (fun n => a n ≠ -1)).card : ℝ))
      Filter.atTop (nhds (1 / 10 : ℝ)) := by
  sorry

end OMA.S_oeis_a375348
