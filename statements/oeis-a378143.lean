import Mathlib

/-!
# A378143: a(n) is the smallest prime of the form (2*p)^(2^n) + 1 for some prime p.

Source: https://oeis.org/A378143
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A378143 (Juri-Stepan Gerasimov, Nov 17 2024):
Conjecture: the last digit of each value of a(n), where n >= 1, is 7.

Conventions:
* The sequence has offset 0 (data 5, 17, 257, 65537, 808551180810136214718004658177,
  9807585394417153072393128067370344132933540474708183331242417216238928121991128579833857, ...).
* a(n) is the least prime of the form (2p)^(2^n) + 1 with p prime; the conjecture is stated for
  every least such prime m (`IsLeast`), for every n >= 1. The last decimal digit is m % 10.
-/

namespace OMA.S_oeis_a378143

/-- The conjecture recorded in A378143. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ q = (2 * p) ^ (2 ^ n) + 1} m →
    m % 10 = 7 := by
  sorry

end OMA.S_oeis_a378143
