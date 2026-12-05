import Mathlib

/-!
# OEIS A071060: Largest n-digit prime with only prime digits

Source: https://oeis.org/A071060
Credit: @max-otc

Claim (Bill McEachen's conjecture): a(n) ~ floor((7/9) * 10^n) as n → ∞.
Conventions: offset 1; a(n) is the largest prime with exactly n decimal digits, all of which are prime (2, 3, 5, 7). It is defined via Nat.findGreatest below 10^n. The asymptotic is stated over ℝ with Asymptotics.IsEquivalent at atTop.
-/

namespace OMA.S_oeis_a071060

/-- Largest n-digit prime all of whose decimal digits are prime. -/
def a (n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun k => k.Prime ∧ (Nat.digits 10 k).length = n ∧ ∀ d ∈ Nat.digits 10 k, d.Prime)
    (10 ^ n)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((⌊(7 / 9 : ℝ) * 10 ^ n⌋₊ : ℕ) : ℝ)) := by
  sorry

end OMA.S_oeis_a071060
