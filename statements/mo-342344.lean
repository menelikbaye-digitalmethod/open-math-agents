import Mathlib

/-!
# Infinitely many primes divide the floors ⌊rⁿ⌋ for non-integer r > 1

Source: https://mathoverflow.net/questions/342344
Credit: @MBMMurad

For r ∈ ℝ let 𝒫_r = {p prime : ∃ n ∈ ℕ, p ∣ ⌊rⁿ⌋}. The asker asks for which r this set is infinite,
notes that it is finite for integers r, and states the natural conjecture "𝒫_r is infinite ⟺
r ∈ ℝ \ ℤ", supported by computations. We state the substantive direction for r > 1: every
non-integer r > 1 has infinitely many such primes.

Reading: we restrict to r > 1, the case the question is about. For 0 < |r| < 1 (and for r = 0) some
⌊rⁿ⌋ with n ≥ 1 is 0, which every prime divides, so the set is trivially infinite; negative r with
|r| > 1 mixes signs and is not considered. n ranges over ℕ (n = 0 gives ⌊1⌋ = 1, no primes).
-/

namespace OMA.S_mo_342344

/-- `𝒫_r`: the primes dividing `⌊r ^ n⌋` for some `n`. -/
def primesDividingFloors (r : ℝ) : Set ℕ :=
  {p | p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ ⌊r ^ n⌋}

/-- For every non-integer `r > 1`, infinitely many primes divide some `⌊r ^ n⌋`. -/
theorem main : ∀ r : ℝ, 1 < r → (∀ m : ℤ, r ≠ m) → (primesDividingFloors r).Infinite := by
  sorry

end OMA.S_mo_342344
