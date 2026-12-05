import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2

-- Removing a full odd prime power preserves the two-adic valuation.
-- Multiplicativity of the unitary divisor sum gives the exact positive deficit.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → 2 < q → q ∣ n →
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧ m.Coprime q ∧
      padicValNat 2 m = padicValNat 2 n ∧
      (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) + d = 2 * m ∧
      d * (1 + q ^ n.factorization q) = 2 * m

-- For a deficient cofactor, test the integer ratio of its unitary sum to its
-- deficit. Only ratios that are odd powers of a prime coprime to m matter.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m d : ℕ, 0 < m → 0 < d → A < padicValNat 2 m →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) + d = 2 * m →
    ∀ q e : ℕ, q.Prime → 5 ≤ q → m.Coprime q → 3 ≤ e → Odd e →
      d * (1 + q ^ e) = 2 * m → q ≤ 2 * padicValNat 2 m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3.H3 := by
  rintro hremove ⟨A, hbound⟩
  refine ⟨A, ?_⟩
  intro n hn ha _ _ q hq hfive hd he ho _ _
  obtain ⟨m, d, hm, hpos, hcop, hv, hsum, hratio⟩ :=
    hremove n q hn hq (by omega) hd
  rw [← hv] at ha ⊢
  exact hbound m d hm hpos ha hsum q (n.factorization q) hq hfive hcop he ho hratio

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2
