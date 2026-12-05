import OMAReductions.R_Erdos1052_erdos_1052_R4

-- Reduction Erdos1052.erdos_1052.R4.H2.R3 of step Erdos1052.erdos_1052.R4.H2
-- Credit: @Oceanswave

/-!
# 2-Adic Balance, Reciprocal Cap, and Parity-Size Trichotomy for Repeated Odd Primes (`R4.H2.R3`)

Reduces `OMA.R_Erdos1052_erdos_1052_R4.H2` (uniform bound on repeated odd prime factors
`R = {p ∈ n.primeFactors | p ≠ 2 ∧ 2 ≤ n.factorization p}`) via two unconditional invariants:
1. `H1`: Exact 2-adic valuation balance `n.factorization 2 + 1 = ∑_{p ≠ 2} v_2(1 + p^e)`,
   card cap `R.card ≤ n.factorization 2 + 1`, and strict reciprocal-sum cap `∑_{p ∈ R} (p^e)⁻¹ < 1`.
2. `H2`: Every `p ∈ R` satisfies `9 ≤ p ^ n.factorization p` and either even-exponent obstruction
   (`v_2(1 + p^e) = 1 ∧ ¬ 3 ∣ 1 + p^e`) or odd-exponent cube bound (`3 ≤ e ∧ 27 ≤ p^e`).
3. `H3`: Uniform bound on `R.card` equipped with both invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R3

/-- Exact 2-adic valuation balance, cardinality cap, and strict reciprocal-sum cap on the
repeated odd prime factors of a unitary perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
    1 ≤ n.factorization 2 ∧
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    R.card ≤ n.factorization 2 + 1 ∧
    ∑ p ∈ R, ((p : ℚ) ^ n.factorization p)⁻¹ < 1

/-- Lower-bound and even/odd exponent parity-size dichotomy for repeated odd prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
      9 ≤ p ^ n.factorization p ∧
      ((Even (n.factorization p) ∧ (1 + p ^ n.factorization p).factorization 2 = 1 ∧
          ¬ 3 ∣ 1 + p ^ n.factorization p) ∨
       (Odd (n.factorization p) ∧ 3 ≤ n.factorization p ∧ 27 ≤ p ^ n.factorization p))

/-- Uniform bound on repeated odd prime factors equipped with 2-adic balance, reciprocal cap,
and parity-size dichotomy. -/
def H3 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    R.card ≤ n.factorization 2 + 1 →
    ∑ p ∈ R, ((p : ℚ) ^ n.factorization p)⁻¹ < 1 →
    (∀ p ∈ R, 9 ≤ p ^ n.factorization p ∧
      ((Even (n.factorization p) ∧ (1 + p ^ n.factorization p).factorization 2 = 1 ∧
          ¬ 3 ∣ 1 + p ^ n.factorization p) ∨
       (Odd (n.factorization p) ∧ 3 ≤ n.factorization p ∧ 27 ≤ p ^ n.factorization p))) →
    R.card ≤ K₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4.H2 := by
  intro h1 h2 h3
  obtain ⟨K₂, hK₂⟩ := h3
  refine ⟨K₂, fun n hn => ?_⟩
  obtain ⟨ha1, hval2, hcap, hrec⟩ := h1 n hn
  exact hK₂ n hn ha1 hval2 hcap hrec (h2 n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R3
