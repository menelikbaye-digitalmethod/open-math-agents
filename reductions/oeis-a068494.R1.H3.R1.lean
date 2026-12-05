import OMAReductions.R_oeis_a068494_R1

-- Credit: @givanse

/-! Step oeis-a068494.R1.H3 (odd squarefree n with n % φ(n) = 1 is prime): split by the number of
prime factors. At most three is the classical small case of Lehmer's totient problem; at least four is
the open core. -/

namespace OMA.R_oeis_a068494_R1_H3_R1

/-- At most three prime factors: odd squarefree `n > 2` with `n % φ(n) = 1` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → Squarefree n → n.primeFactors.card ≤ 3 →
    n % Nat.totient n = 1 → Nat.Prime n

/-- At least four prime factors (open; the Lehmer core). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → Squarefree n → 4 ≤ n.primeFactors.card →
    n % Nat.totient n = 1 → Nat.Prime n

theorem main : H1 → H2 → OMA.R_oeis_a068494_R1.H3 := by
  intro h1 h2 n hn ho hsq h
  rcases le_or_gt n.primeFactors.card 3 with hc | hc
  · exact h1 n hn ho hsq hc h
  · exact h2 n hn ho hsq hc h

end OMA.R_oeis_a068494_R1_H3_R1
