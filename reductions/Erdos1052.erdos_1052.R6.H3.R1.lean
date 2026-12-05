import OMAReductions.R_Erdos1052_erdos_1052_R6

-- Reduction Erdos1052.erdos_1052.R6.H3.R1 of step Erdos1052.erdos_1052.R6.H3
-- Credit: @Oceanswave

/-!
# Mod-6 Repetition Structure and Odd Prime-Count Bounds for Frei's Family (`R6.H3.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R6.H3` (finiteness of Frei's family of unitary perfect numbers
with `a = v_2(n) ≥ 50` even and every odd prime power `≡ 1 (mod 3)`) via two unconditional
structural theorems:
1. `H1`: Every odd prime power `p ^ e ∥ n` in Frei's family satisfies `7 ≤ p ^ e`, `p ^ e % 6 = 1`,
   and whenever `p % 3 = 2`, the exponent `e` is forced to be even (`e ≥ 2`) with exact 2-adic
   contribution `(1 + p ^ e).factorization 2 = 1`.
2. `H2`: Exact rational abundancy conservation and odd prime-count bounds
   `5 ≤ (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`.
3. `H3`: Finiteness of Frei's family equipped with these structural constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1

/-- Mod-6 classification and forced even-exponent repetition for primes `p ≡ 2 (mod 3)` in Frei's
family. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Even (padicValNat 2 n) → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧
      p ^ n.factorization p % 6 = 1 ∧
      (p % 3 = 2 → Even (n.factorization p) ∧ 2 ≤ n.factorization p ∧
        (1 + p ^ n.factorization p).factorization 2 = 1)

/-- Rational abundancy conservation and odd prime-count bounds in Frei's family. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, 7 ≤ p ^ n.factorization p) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    5 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

/-- Finiteness of Frei's family equipped with mod-6 repetition and rational abundancy invariants. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧
      p ^ n.factorization p % 6 = 1 ∧
      (p % 3 = 2 → Even (n.factorization p) ∧ 2 ≤ n.factorization p ∧
        (1 + p ^ n.factorization p).factorization 2 = 1)) ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    5 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6.H3 := by
  intro h1 h2 h3
  refine h3.subset ?_
  rintro n ⟨hn, heven, h50, hmod3⟩
  have hstruct := h1 n hn heven h50 hmod3
  have hge7 : ∀ p ∈ n.primeFactors.erase 2, 7 ≤ p ^ n.factorization p :=
    fun p hp => (hstruct p hp).1
  obtain ⟨hrat, hge5, hle⟩ := h2 n hn h50 hge7
  exact ⟨hn, heven, h50, hstruct, hrat, hge5, hle⟩

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1
