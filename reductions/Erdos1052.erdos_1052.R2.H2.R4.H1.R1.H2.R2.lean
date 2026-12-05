import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2

-- The odd part m of T n records the multiplicity of every expanded prime.
-- Cancelling the internal factors in the expansion leaves n and the terminal twos.
def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, Odd m ∧
      n * (∏ p ∈ m.primeFactors, (1+p)^m.factorization p) =
        2^(T n).factorization 2 * m ∧
      ∀ r, Nat.Prime r → r ≠ 2 → m.factorization r = (T n).factorization r

-- In the product identity the exponent of the largest odd prime is forced
-- by n. Descending through the primes forces all remaining multiplicities,
-- since every prime divisor of p+1 is smaller than the odd prime p.
def H2 : Prop :=
  ∀ A B : ℕ, {k : ℕ | let x := 2^(2^k : ℕ)+1
    ¬ Nat.Prime x ∧ Squarefree x ∧ ∃ e m : ℕ, Odd m ∧
      x * (∏ p ∈ m.primeFactors, (1+p)^m.factorization p) = 2^e * m ∧
      2^e ≤ A * x ∧
      ∀ r, Nat.Prime r → r ≠ 2 → m.factorization r ≤ 1 + B.factorization r}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.H2 := by
  intro balance finiteIndices T htwo hstep A B
  apply (finiteIndices A B).subset
  intro k hk
  let x : ℕ := 2^(2^k : ℕ)+1
  obtain ⟨hc, hs, hsize, hmult⟩ := hk
  obtain ⟨m, hm, heq, hval⟩ := balance T htwo hstep x (by dsimp [x]; positivity)
  exact ⟨hc, hs, (T x).factorization 2, m, hm, heq, hsize,
    fun r hr hodd => (hval r hr hodd).le.trans (hmult r hr hodd)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2
