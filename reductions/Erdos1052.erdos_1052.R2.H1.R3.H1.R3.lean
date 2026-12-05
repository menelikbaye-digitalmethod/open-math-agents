import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3

/-!
# Exact two-adic valuation decomposition and mod-4 parity surplus for R2.H1.R3.H1

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H1` (bounding `R.card`) via exact 2-adic valuation balance:
- `H1`: `1 ≤ v_2(n)` and `v_2(n) + 1 = ∑ p ∈ n.primeFactors.erase 2, v_2(1 + p ^ e_p)` with
  every odd prime term at least `1`.
- `H2`: even-exponent repeated primes contribute `v_2 = 1`, simple primes `p ≡ 3 (mod 4)`
  contribute `v_2 ≥ 2`, yielding `(S.filter (· % 4 = 3)).card + S.card + R.card ≤ v_2(n) + 1`.
- `H3`: uniform bound `R.card ≤ K` given these exact two-adic valuation and mod-4 invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3

/-- Exact two-adic valuation balance over all odd prime-power components of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 ∧
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Mod-4 parity classification of two-adic valuations and Subbarao-Warren weight inequality. -/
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

/-- Uniform bound on `R.card` under exact two-adic valuation decomposition and mod-4 surplus. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    R.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn h4 => ?_⟩
  obtain ⟨ha1, hsum2, hge1⟩ := h1 n hn h4
  obtain ⟨heven, hmod3, hwt⟩ := h2 n hn h4 hsum2 hge1
  exact hK n hn h4 ha1 hsum2 heven hmod3 hwt

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3
