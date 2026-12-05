import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2

/-!
# Exact two-adic valuation decomposition and mod-4 parity surplus reduction

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H2` using the exact two-adic valuation balance of
unitary perfect numbers and Subbarao-Warren mod-4 parity classification:
- `H1`: exact two-adic valuation identity
  `n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2`
  with every odd prime contributing at least `1`.
- `H2`: every even-exponent repeated odd prime `q ∈ R` has `(1 + q ^ e_q).factorization 2 = 1`,
  every simple odd prime `p ∈ S` with `p % 4 = 3` has `2 ≤ (1 + p).factorization 2`, and
  `(S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1`.
- `H3`: uniform bound on repeated odd prime exponents given these exact two-adic valuation
  and mod-4 parity invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3

/-- Exact two-adic valuation balance across all odd prime-power components of a unitary
perfect number with at least four simple odd prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 ∧
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Mod-4 parity classification of two-adic valuations for repeated even-exponent primes and
`p ≡ 3 (mod 4)` simple primes, yielding the refined two-adic weight bound. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2) →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) ∧
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1

/-- Uniform bound on repeated odd prime exponents under the exact two-adic valuation
decomposition and mod-4 parity surplus bounds. -/
def H3 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    ∀ p ∈ R, n.factorization p ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨E, hE⟩ := h3
  refine ⟨E, fun n hn h4 p hp => ?_⟩
  obtain ⟨ha1, hsum2, hge1⟩ := h1 n hn h4
  obtain ⟨heven, hmod3, hwt⟩ := h2 n hn h4 hsum2 hge1
  exact hE n hn h4 ha1 hsum2 heven hmod3 hwt p hp

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3
