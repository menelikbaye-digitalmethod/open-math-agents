import OMAReductions.R_OeisA233566_conjecture_2_R1

-- Reduction OeisA233566.conjecture_2.R1.H2.R1 of step OeisA233566.conjecture_2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA233566_conjecture_2_R1_H2_R1

/-- For even inputs, search odd remainders with nonsquare totient after testing
 the witnesses `p = 2` and `p = 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n →
    ¬ Nat.Prime (4 * (n - 2).totient - 1) →
    ¬ Nat.Prime (9 * (n - 3).totient - 1) →
    ∃ p m : ℕ, 3 < p ∧ p.Prime ∧ Odd m ∧ p + m = n ∧
      ¬ IsSquare m.totient ∧ Nat.Prime (p ^ 2 * m.totient - 1)

/-- For odd inputs, use the odd part of the even remainder to compute its totient
 after testing the witnesses `p = 2` and `p = 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Odd n →
    ¬ Nat.Prime (4 * (n - 2).totient - 1) →
    ¬ Nat.Prime (9 * (n - 3).totient - 1) →
    ∃ p k m : ℕ, 3 < p ∧ p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧
      ¬ IsSquare (2 ^ k * m.totient) ∧ Nat.Prime (p ^ 2 * (2 ^ k * m.totient) - 1)

private theorem totient_pow_two_mul (k m : ℕ) (hm : Odd m) :
    (2 ^ (k + 1) * m).totient = 2 ^ k * m.totient := by
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  rw [Nat.totient_mul (hc.pow_left (k + 1)), Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem main : H1 → H2 → OMA.R_OeisA233566_conjecture_2_R1.H2 := by
  intro h1 h2 n hn
  by_cases htwo : Nat.Prime (4 * (n - 2).totient - 1)
  · exact ⟨2, by omega, Nat.prime_two, by simpa using htwo⟩
  by_cases hthree : Nat.Prime (9 * (n - 3).totient - 1)
  · exact ⟨3, by omega, Nat.prime_three, by simpa using hthree⟩
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨p, m, _, hp, hm, hsum, _, hq⟩ := h1 n hn he htwo hthree
    have hmpos : 0 < m := hm.pos
    refine ⟨p, by omega, hp, ?_⟩
    rwa [show n - p = m by omega]
  · obtain ⟨p, k, m, _, hp, hm, hsum, _, hq⟩ := h2 n hn ho htwo hthree
    have hr : 0 < 2 ^ (k + 1) * m := Nat.mul_pos (pow_pos (by decide) _) hm.pos
    refine ⟨p, by omega, hp, ?_⟩
    rwa [show n - p = 2 ^ (k + 1) * m by omega, totient_pow_two_mul k m hm]

end OMA.R_OeisA233566_conjecture_2_R1_H2_R1
