import OMAReductions.R_oeis_a037225_R1

-- Credit: @givanse

/-! Step oeis-a037225.R1.H2 (squarefree composite `m = 2n + 1`: `φ(m) ∤ m - 1`), split by the number of prime factors of `m`. At most three is the classical small case of Lehmer's problem (same lemmas as a215486.R1.H2); at least four is the open core. -/

namespace OMA.R_oeis_a037225_R1_H2_R1

/-- At most three prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) →
    (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) → (2 * n + 1).primeFactors.card ≤ 3 →
    ¬ (2 * n + 1).totient ∣ 2 * n

/-- At least four prime factors (open; the Lehmer core). -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) →
    (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) → 4 ≤ (2 * n + 1).primeFactors.card →
    ¬ (2 * n + 1).totient ∣ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a037225_R1.H2 := by
  intro h1 h2 n hE hd
  rcases le_or_gt (2 * n + 1).primeFactors.card 3 with hc | hc
  · exact h1 n hE hd hc
  · exact h2 n hE hd hc

end OMA.R_oeis_a037225_R1_H2_R1

