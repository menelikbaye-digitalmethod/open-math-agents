import OMAReductions.R_Erdos1052_erdos_1052_R5

-- Reduction Erdos1052.erdos_1052.R5.H2.R1 of step Erdos1052.erdos_1052.R5.H2
-- Credit: @Oceanswave

/-!
# Exact 2-Adic Parity Balance and Rational Abundancy Conservation for `R5.H2`

Reduces `OMA.R_Erdos1052_erdos_1052_R5.H2` (linear prime-factor cap `q ≤ 2 * v_2(n)` for large
`v_2(n)`) by supplying two classical unconditional unitary-perfect invariants:
1. `H1`: Exact 2-adic valuation balance `v_2(n) + 1 = ∑_{p ∣ n, p ≠ 2} v_2(1 + p^{v_p(n)})` and
   the Subbarao-Warren mod-4 parity weight bound.
2. `H2`: Exact rational unitary abundancy conservation `(1 + 2^{-a}) * ∏_{p ≠ 2} (1 + p^{-e}) = 2`
   and the strict reciprocal-sum cap `∑_{p ≠ 2} p^{-e} < 1`.
3. `H3`: The linear prime-factor cap core equipped with both invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R1

/-- Exact 2-adic valuation balance and Subbarao-Warren mod-4 parity weight inequality. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1

/-- Rational unitary abundancy conservation and strict odd prime-power reciprocal-sum cap. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ < 1

/-- Linear prime-factor bound core carrying exact 2-adic parity balance and reciprocal-sum cap. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ < 1 →
    ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5.H2 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, fun n hn hgt => ?_⟩
  obtain ⟨ha1, hsum2, hwt⟩ := h1 n hn
  obtain ⟨hrat, hrec⟩ := h2 n hn ha1
  exact hA n hn hgt ha1 hsum2 hwt hrat hrec

end OMA.R_Erdos1052_erdos_1052_R5_H2_R1
