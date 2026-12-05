import OMAReductions.R_oeis_a386703_R1

-- Reduction oeis-a386703.R1.H4.R1 of step oeis-a386703.R1.H4
-- Credit: @journeyseeker29-dotcom
--
-- Split at n = 3000. Computed p(n), q(n) exactly for n ≤ 3000: among the 1473 admissible n
-- (7 < n, 24n+1 not a square, p(n) odd) q(n) never divides p(n)+1. No 2-adic obstruction
-- covers all cases (v₂ q(n) > v₂ (p(n)+1) fails for 646 of them, e.g. n = 13), so the
-- split is by size: H1 is a finite computation, H2 the tail.

namespace OMA.R_oeis_a386703_R1_H4_R1

open OMA.S_oeis_a386703

/-- The finite range `7 < n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 7 < n → n ≤ 3000 → ¬ IsSquare (24 * n + 1) → Odd (p n) →
    ¬ (q n : ℤ) ∣ (p n : ℤ) + 1

/-- The tail `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ¬ IsSquare (24 * n + 1) → Odd (p n) →
    ¬ (q n : ℤ) ∣ (p n : ℤ) + 1

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1.H4 := by
  intro h1 h2 n hn hsq hodd
  by_cases h : n ≤ 3000
  · exact h1 n hn h hsq hodd
  · exact h2 n (by omega) hsq hodd

end OMA.R_oeis_a386703_R1_H4_R1
