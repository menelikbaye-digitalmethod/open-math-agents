import Mathlib

/-!
# Primes 4m+3 as double radicals of primes 4m+1

Source: https://mathoverflow.net/questions/352006

Credit: @max-otc

Claim (as asked, stated in the expected direction): for every prime q ≡ 3 (mod 4) there exist
primes p₁, p₂ both ≡ 1 (mod 4) with q = √(p₁ + √(p₂ + q)), with square roots taken in ℝ.
-/

namespace OMA.S_mo_352006

theorem main : ∀ q : ℕ, q.Prime → q % 4 = 3 →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧
      (q : ℝ) = Real.sqrt ((p₁ : ℝ) + Real.sqrt ((p₂ : ℝ) + (q : ℝ))) := by
  sorry

end OMA.S_mo_352006
