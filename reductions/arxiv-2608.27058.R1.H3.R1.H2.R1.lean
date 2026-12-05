import OMAReductions.R_arxiv_2608_27058_R1_H3_R1

/-!
# Reduction arxiv-2608.27058.R1.H3.R1.H2.R1: odd-prime split of the tangent-to-secant window

The parent excludes simultaneous `p^2`-divisibility of consecutive zigzag numbers
`zigzag(2k+1)` and `zigzag(2k+2)` for every odd prime `p` and every odd index
in the first mod-`p^3` period window. That family of primes splits into the
special prime `p = 3` (H1) and the primes `p ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H2_R1

open OMA.S_arxiv_2608_27058

/-- The special prime `p = 3`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 * k + 1 < 3 + (3 : ℕ) ^ 2 * Nat.lcm (3 - 1) 4 →
    ¬ ((3 : ℕ) ^ 2 ∣ zigzag (2 * k + 1) ∧ (3 : ℕ) ^ 2 ∣ zigzag (2 * k + 2))

/-- Odd primes `p ≥ 5`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ k : ℕ, 2 * k + 1 < 3 + p ^ 2 * Nat.lcm (p - 1) 4 →
      ¬ (p ^ 2 ∣ zigzag (2 * k + 1) ∧ p ^ 2 ∣ zigzag (2 * k + 2))

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1_H3_R1.H2 := by
  intro h3 hge p hp hp2 k hwin
  have hge3 : 3 ≤ p := by
    have := hp.two_le
    have := hp2
    omega
  rcases eq_or_lt_of_le hge3 with rfl | hlt
  · exact h3 k hwin
  · have hp4 : p ≠ 4 := by
      intro h
      subst h
      exact (by decide : ¬ Nat.Prime 4) hp
    have hge5 : 5 ≤ p := by omega
    exact hge p hp hge5 k hwin

end OMA.R_arxiv_2608_27058_R1_H3_R1_H2_R1
