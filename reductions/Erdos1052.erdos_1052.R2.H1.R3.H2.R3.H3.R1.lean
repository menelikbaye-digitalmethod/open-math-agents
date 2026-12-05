import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3
import Mathlib

/-!
# Two-adic balance of the unitary divisor sum, reduction for R2.H1.R3.H2.R3.H3

Write `n = 2^a m` with `m` odd and `a = v_2(n) ≥ 1`. For a unitary perfect `n` the identity
`σ*(n) = (1 + 2^a) ∏_{p^e ∥ m} (1 + p^e) = 2^(a+1) m` has an odd first factor. Hence:
- the Fermat-type factor `2^a + 1` divides `n` (all its prime factors are odd primes of `n`);
- the exact two-adic balance `∑_{p^e ∥ m} v_2(1 + p^e) = a + 1` holds;
- every odd component with even exponent contributes exactly one factor 2
  (an odd square is `1 mod 8`, so `1 + p^(2k) ≡ 2 mod 8`).

`H1` is this structural lemma. `H2` is the uniform relative gap of the node, where these
constraints may be used as additional hypotheses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1

/-- Two-adic balance of a unitary perfect number with `v_2(n) ≥ 1`: the factor `2^a + 1`
divides `n`, the two-adic valuations of the odd factors `1 + p^e` sum to `a + 1`, and each odd
component with even exponent contributes exactly one factor `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (2 ^ n.factorization 2 + 1) ∣ n ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 ∧
    ∀ p ∈ n.primeFactors.erase 2, Even (n.factorization p) →
      (1 + p ^ n.factorization p).factorization 2 = 1

/-- Uniform relative deficit gap, with the two-adic balance constraints available. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    (2 ^ n.factorization 2 + 1) ∣ n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors.erase 2, Even (n.factorization p) →
      (1 + p ^ n.factorization p).factorization 2 = 1) →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H3 := by
  intro h1 h2 c
  obtain ⟨D, hD⟩ := h2 c
  refine ⟨D, fun n hn h4 => ?_⟩
  dsimp only
  intro U hUR hc hord ha3
  obtain ⟨hdiv, hsum, heven⟩ := h1 n hn (by omega)
  exact hD n hn h4 hdiv hsum heven U hUR hc hord ha3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1
-- Re-run after the statement or reduction merged upstream.
