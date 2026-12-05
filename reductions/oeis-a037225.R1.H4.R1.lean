import OMAReductions.R_oeis_a037225_R1

-- Credit: @givanse

/-! Step oeis-a037225.R1.H4 (squarefree `m = 2n + 1 ≡ 1 (mod 4)`: `φ(m) ≠ (m - 1)/2`), split by the number of prime factors of `m`. If `φ(m) = n` then `φ(m) ∣ m - 1 = 2n`, so the a215486 lemmas rule out `ω ≤ 3` (and `ω = 1` gives `φ = 2n ≠ n`); at least four is the open core. -/

namespace OMA.R_oeis_a037225_R1_H4_R1

/-- At most three prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) → (2 * n + 1) % 4 = 1 →
    (2 * n + 1).primeFactors.card ≤ 3 → (2 * n + 1).totient ≠ n

/-- At least four prime factors (open; a solution is a Lehmer number). -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) → (2 * n + 1) % 4 = 1 →
    4 ≤ (2 * n + 1).primeFactors.card → (2 * n + 1).totient ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a037225_R1.H4 := by
  intro h1 h2 n hE hm
  rcases le_or_gt (2 * n + 1).primeFactors.card 3 with hc | hc
  · exact h1 n hE hm hc
  · exact h2 n hE hm hc

end OMA.R_oeis_a037225_R1_H4_R1

