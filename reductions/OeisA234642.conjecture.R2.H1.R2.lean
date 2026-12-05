import OMAReductions.R_OeisA234642_conjecture_R2

/-! Split the prime-sum problem according to whether three has a prime complement. -/

-- Reduction OeisA234642.conjecture.R2.H1.R2 of step OeisA234642.conjecture.R2.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA234642_conjecture_R2_H1_R2

/-- Binary Goldbach on composite halves when the complement of three is not prime. -/
def H1 : Prop :=
  ∀ t : ℕ, 8 ≤ t → ¬ t.Prime → ¬ (2 * t - 3).Prime →
    ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

/-- Redistribute a pair `(3, r)` by transferring at least two from `r` to three,
keeping both entries prime and in nondecreasing order. -/
def H2 : Prop :=
  ∀ r : ℕ, 13 ≤ r → r.Prime → ¬ ((r + 3) / 2).Prime →
    ∃ d : ℕ, 2 ≤ d ∧ 2 * d + 3 ≤ r ∧ (d + 3).Prime ∧ (r - d).Prime

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2.H1 := by
  intro goldbach shift t ht ht_composite
  by_cases h : (2 * t - 3).Prime
  · have hhalf : (2 * t - 3 + 3) / 2 = t := by omega
    obtain ⟨d, hd, horder, hp, hq⟩ :=
      shift (2 * t - 3) (by omega) h (by simpa only [hhalf] using ht_composite)
    exact ⟨d + 3, (2 * t - 3) - d, by omega, by omega, hp, hq, by omega⟩
  · obtain ⟨p, q, hpq, hp, hq, hsum⟩ := goldbach t ht ht_composite h
    have hq_ne_two : q ≠ 2 := by omega
    obtain ⟨j, hj⟩ := hq.odd_of_ne_two hq_ne_two
    have hp_ne_two : p ≠ 2 := by omega
    obtain ⟨i, hi⟩ := hp.odd_of_ne_two hp_ne_two
    have hp_ne_three : p ≠ 3 := by
      intro hp3
      have hq_eq : 2 * t - 3 = q := by omega
      exact h (hq_eq.symm ▸ hq)
    have hp_two_le := hp.two_le
    exact ⟨p, q, by omega, hpq, hp, hq, hsum⟩

end OMA.R_OeisA234642_conjecture_R2_H1_R2
