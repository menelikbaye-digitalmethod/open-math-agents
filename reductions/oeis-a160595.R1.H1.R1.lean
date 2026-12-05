import OMAReductions.R_oeis_a160595_R1

-- Credit: @givanse

/-! Step oeis-a160595.R1.H1 (Lehmer's totient problem for odd squarefree composites): split by the
number of prime factors. At most three is the classical small case; at least four is the open core. -/

namespace OMA.R_oeis_a160595_R1_H1_R1

/-- At most three prime factors. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime →
    n.primeFactors.card ≤ 3 → ¬ Nat.totient n ∣ n - 1

/-- At least four prime factors (open; the Lehmer core). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime →
    4 ≤ n.primeFactors.card → ¬ Nat.totient n ∣ n - 1

theorem main : H1 → H2 → OMA.R_oeis_a160595_R1.H1 := by
  intro h1 h2 n hn ho hsq hnp
  rcases le_or_gt n.primeFactors.card 3 with hc | hc
  · exact h1 n hn ho hsq hnp hc
  · exact h2 n hn ho hsq hnp hc

end OMA.R_oeis_a160595_R1_H1_R1
