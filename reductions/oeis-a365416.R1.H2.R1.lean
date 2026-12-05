import OMAReductions.R_oeis_a365416_R1
import Mathlib
/-!
# A365416, step `oeis-a365416.R1.H2`: `q^b = p^a + 2` modulo `8` and `3`
Here `p`, `q` are odd primes with `q^b = p^a + 2`, `a ≥ 3`, `b ≥ 2`.
* `H1`: `b` even and (`a` even or `p ≢ 7 (mod 8)`): an odd square is `1 (mod 8)`, while
  `p^a + 2` is `3` (`a` even) or `p + 2` (`a` odd) modulo `8`.
* `H2`: `a` even and `p, q ≠ 3`: `p^a ≡ 1 (mod 3)` forces `3 ∣ q^b`.
* `H3`: the remaining cases (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a365416_R1_H2_R1

/-- Even `b`, excluded modulo `8`. -/
def H1 : Prop := ∀ k p a q b : ℕ, 1 ≤ k → p.Prime → q.Prime → 3 ≤ a → 2 ≤ b →
    2 * k - 1 = p ^ a → 2 * k + 1 = q ^ b →
    Even b → (Even a ∨ p % 8 ≠ 7) → k = 13

/-- Even `a`, excluded modulo `3`. -/
def H2 : Prop := ∀ k p a q b : ℕ, 1 ≤ k → p.Prime → q.Prime → 3 ≤ a → 2 ≤ b →
    2 * k - 1 = p ^ a → 2 * k + 1 = q ^ b →
    Even a → p ≠ 3 → q ≠ 3 → k = 13

/-- The remaining cases. -/
def H3 : Prop := ∀ k p a q b : ℕ, 1 ≤ k → p.Prime → q.Prime → 3 ≤ a → 2 ≤ b →
    2 * k - 1 = p ^ a → 2 * k + 1 = q ^ b →
    ¬ (Even b ∧ (Even a ∨ p % 8 ≠ 7)) → ¬ (Even a ∧ p ≠ 3 ∧ q ≠ 3) → k = 13

theorem main : H1 → H2 → H3 → OMA.R_oeis_a365416_R1.H2 := by
  intro h1 h2 h3 k p a q b c1 c2 c3 c4 c5 c6 c7
  by_cases d1 : Even b ∧ (Even a ∨ p % 8 ≠ 7)
  · exact h1 k p a q b c1 c2 c3 c4 c5 c6 c7 d1.1 d1.2
  by_cases d2 : Even a ∧ p ≠ 3 ∧ q ≠ 3
  · exact h2 k p a q b c1 c2 c3 c4 c5 c6 c7 d2.1 d2.2.1 d2.2.2
  exact h3 k p a q b c1 c2 c3 c4 c5 c6 c7 d1 d2

end OMA.R_oeis_a365416_R1_H2_R1
