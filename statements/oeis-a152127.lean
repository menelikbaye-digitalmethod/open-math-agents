import Mathlib

/-!
# A152127: cousin primes have the same asymptotic density as twins

Source: https://oeis.org/A152127
Credit: @prbuckley

The sequence is the sum of lesser members of cousin-prime pairs (p, p+4)
with p ≤ 10^n. The entry's convention is to count a pair when its first
member is at most the bound.

A comment states that, according to the first Hardy–Littlewood conjecture,
cousin primes have the same asymptotic density as the twin primes. We
formalize that as an equivalence of counting functions: the number of
p ≤ n with p and p+4 both prime is asymptotically equivalent to the number
of p ≤ n with p and p+2 both prime.
-/

namespace OMA.S_oeis_a152127

open Filter

/-- Number of twin-prime pairs whose lesser member is at most `n`. -/
def twinPairCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (p + 2).Prime).card

/-- Number of cousin-prime pairs whose lesser member is at most `n`. -/
def cousinPairCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (p + 4).Prime).card

/-- Cousin primes have the same Hardy–Littlewood asymptotic density as twins. -/
theorem main :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (cousinPairCount n : ℝ))
      (fun n : ℕ => (twinPairCount n : ℝ)) := by
  sorry

end OMA.S_oeis_a152127
