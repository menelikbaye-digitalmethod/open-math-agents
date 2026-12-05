import OMAReductions.R_OeisA234642_conjecture_R2

-- Reduction OeisA234642.conjecture.R2.H2.R2 of step OeisA234642.conjecture.R2.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA234642_conjecture_R2_H2_R2

/-- Existence of a non-diagonal odd-prime partition when 3 cannot occur. -/
def H1 : Prop :=
  ∀ t : ℕ, 11 ≤ t → t.Prime → ¬ (2 * t - 3).Prime →
    ∃ p q : ℕ, 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * t

/-- Two non-diagonal odd-prime partitions when the partition with 3 exists. -/
def H2 : Prop :=
  ∀ t : ℕ, 11 ≤ t → t.Prime → (2 * t - 3).Prime →
    ∃ p r : ℕ, 3 ≤ p ∧ p < r ∧ r < t ∧
      p.Prime ∧ (2 * t - p).Prime ∧ r.Prime ∧ (2 * t - r).Prime

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2.H2 := by
  intro h1 h2 t ht htPrime
  by_cases h3 : (2 * t - 3).Prime
  · obtain ⟨p, r, hp3, hpr, hrt, _, _, hr, hrs⟩ := h2 t ht htPrime h3
    exact ⟨r, hr.five_le_of_ne_two_of_ne_three (by omega) (by omega), hrt, hr, hrs⟩
  · obtain ⟨p, q, hp3, hpq, hp, hq, hsum⟩ := h1 t ht htPrime h3
    have hq' : (2 * t - p).Prime := by
      have heq : 2 * t - p = q := by omega
      simpa only [heq] using hq
    have hp_ne_three : p ≠ 3 := by
      intro hp_eq_three
      apply h3
      simpa only [hp_eq_three] using hq'
    exact ⟨p, hp.five_le_of_ne_two_of_ne_three (by omega) hp_ne_three,
      by omega, hp, hq'⟩

end OMA.R_OeisA234642_conjecture_R2_H2_R2
