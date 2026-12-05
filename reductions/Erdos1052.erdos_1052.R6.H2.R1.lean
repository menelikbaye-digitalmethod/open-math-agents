import OMAReductions.R_Erdos1052_erdos_1052_R6

-- Reduction Erdos1052.erdos_1052.R6.H2.R1 of step Erdos1052.erdos_1052.R6.H2
-- Credit: @Oceanswave

/-!
# Graham's 3-Adic Counting and 2-Adic/Abundancy Balance for `3 ∣ n` Unitary Perfects (`R6.H2.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R6.H2` (finiteness of unitary perfect numbers divisible by `3`)
by isolating two unconditional valuation and abundancy invariants:
1. `H1`: Graham's exact 3-adic valuation balance
   `v_3(n) = v_3(1 + 2^{v_2(n)}) + ∑_{p ∣ n, p ≠ 2, 3} v_3(1 + p^{v_p(n)})`, which caps the
   number of primes `p ∉ {2, 3}` with `p ≡ 2 (mod 3)` and odd exponent `v_p(n)` by `v_3(n)`.
2. `H2`: Exact 2-adic parity balance, Subbarao-Warren mod-4 weight bound, and factored rational
   unitary abundancy `(1 + 2^{-a}) * (1 + 3^{-b}) * ∏_{p ∉ {2, 3}} (1 + p^{-e}) = 2`.
3. `H3`: Finiteness of `3 ∣ n` unitary perfect numbers equipped with both invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1

/-- Graham's exact 3-adic valuation balance and mod-3 odd-exponent prime cap for unitary perfect
numbers divisible by `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    1 ≤ padicValNat 2 n ∧
    1 ≤ n.factorization 3 ∧
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3

/-- Exact 2-adic parity balance, mod-4 weight bound, and factored rational unitary abundancy
conservation for unitary perfect numbers divisible by `3`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    1 ≤ padicValNat 2 n → 1 ≤ n.factorization 3 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2

/-- Finiteness of unitary perfect numbers divisible by `3` equipped with Graham's 3-adic balance,
2-adic parity balance, and factored rational abundancy conservation. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧
    1 ≤ padicValNat 2 n ∧ 1 ≤ n.factorization 3 ∧
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 ∧
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6.H2 := by
  intro h1 h2 h3
  refine h3.subset ?_
  rintro n ⟨hn, h3dvd⟩
  obtain ⟨ha1, hb1, hval3, hcap3⟩ := h1 n hn h3dvd
  obtain ⟨hval2, hwt2, hrat⟩ := h2 n hn h3dvd ha1 hb1
  exact ⟨hn, h3dvd, ha1, hb1, hval3, hcap3, hval2, hwt2, hrat⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1
