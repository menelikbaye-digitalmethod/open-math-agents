import OMAReductions.R_oeis_a023887_R1_H2_R1

namespace OMA.R_oeis_a023887_R1_H2_R1_H2_R1

def H1 : Prop := ∀ q : ℕ, q.Prime → q % 4 = 1 →
  ¬ (ArithmeticFunction.sigma (q ^ (q - 1)) (q ^ (q - 1))).Prime

def H2 : Prop := ∀ q : ℕ, q.Prime → q % 4 = 3 →
  ¬ (∑ j ∈ Finset.range q, q ^ (j * q ^ (q - 1))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a023887_R1_H2_R1.H2 := by
  intro h1 h2 q hq h3
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases h4 with h | h
  · exact h1 q hq h
  · have hN : q - 1 + 1 = q := by omega
    rw [ArithmeticFunction.sigma_apply_prime_pow hq, hN]
    exact h2 q hq h

end OMA.R_oeis_a023887_R1_H2_R1_H2_R1
