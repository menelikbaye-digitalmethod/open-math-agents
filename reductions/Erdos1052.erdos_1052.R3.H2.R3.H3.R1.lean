import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3

/-!
# Split balance, exact 2-adic class partition, and seed divisibility for R3.H2.R3.H3

We reduce `Erdos1052.erdos_1052.R3.H2.R3.H3` into four hypotheses (`H1, H2, H3` proved; `H4` open):
- `H1`: `1 ≤ n.factorization 2` and exact split unitary balance over `{2}`, `A(n)` (unit-class odd
  primes), and `C(n)` (`3 (mod 4)` odd-exponent primes).
- `H2`: exact 2-adic partition `n.factorization 2 + 1 = A(n).card + ∑ p ∈ C(n), v_2(1 + p ^ e_p)`.
- `H3`: `2 ^ a + 1 ∣ n / 2 ^ a` and for every `p ∈ C(n)`, `p % 4 = 3 ∧ Odd e_p ∧ 2 ≤ v_2(1 + p ^ e_p)`.
- `H4`: uniform bound on both `A(n).card` and `∑ p ∈ C(n), v_2(1 + p ^ e_p)` carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1

/-- `1 ≤ n.factorization 2` and split unitary balance across `{2}`, `A(n)`, and `C(n)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    let A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
    let C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
    1 ≤ n.factorization 2 ∧
    (1 + 2 ^ n.factorization 2) * (∏ p ∈ A, (1 + p ^ n.factorization p)) *
      (∏ p ∈ C, (1 + p ^ n.factorization p)) =
      2 ^ (n.factorization 2 + 1) * (∏ p ∈ A, p ^ n.factorization p) *
        (∏ p ∈ C, p ^ n.factorization p)

/-- Exact 2-adic valuation partition `a + 1 = A.card + ∑ p ∈ C, v_2(1 + p ^ e_p)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2

/-- Seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` and `p % 4 = 3 ∧ Odd e_p ∧ 2 ≤ v_2` on `C`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 ∧
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
      p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Uniform bound on `A.card` and `∑ p ∈ C, v_2(1 + p ^ e_p)` carrying the exact 2-adic partition,
seed divisibility, and `C`-class mod-4 characterization. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
      p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ (1 + p ^ n.factorization p).factorization 2) →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤ B ∧
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨B, hB⟩ := h4
  refine ⟨B, fun n hpos hprod => ?_⟩
  obtain ⟨ha1, _⟩ := h1 n hpos hprod
  have hpart := h2 n hpos hprod ha1
  obtain ⟨hseed, hC⟩ := h3 n hpos hprod ha1
  exact hB n hpos hprod ha1 hpart hseed hC

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
