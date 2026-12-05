import OMAReductions.R_oeis_a025064_R1_H1_R1_H2_R1

/-!
# Reduction oeis-a025064.R1.H1.R1.H2.R1.H1.R1: one vs two prime factors

The parent treats sifted squarefree composite `n = 2p-1` with at most two prime
factors. That family splits into exactly one prime factor (H1) and exactly two
prime factors (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a025064_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a025064

/-- The sifted case with exactly one prime factor. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    let n := 2*p-1
    1848 < n → ¬ n.Prime → Squarefree n →
    (∀ d a : ℕ, d ≤ 43 → 0 < a → 2*a < d → ¬ d ∣ n+a^2) →
    n.primeFactors.card = 1 → Representable n

/-- The sifted case with exactly two prime factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    let n := 2*p-1
    1848 < n → ¬ n.Prime → Squarefree n →
    (∀ d a : ℕ, d ≤ 43 → 0 < a → 2*a < d → ¬ d ∣ n+a^2) →
    n.primeFactors.card = 2 → Representable n

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hp n h1848 hnp hsq hs hcard
  have hpos : 0 < n.primeFactors.card := by
    rw [Finset.card_pos, Nat.nonempty_primeFactors]
    omega
  have : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
  rcases this with h | h
  · exact h1 p hp h1848 hnp hsq hs h
  · exact h2 p hp h1848 hnp hsq hs h

end OMA.R_oeis_a025064_R1_H1_R1_H2_R1_H1_R1
