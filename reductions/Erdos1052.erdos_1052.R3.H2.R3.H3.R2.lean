import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3

/-!
# Weighted 2-adic count bound, seed prime embedding, and cross-divisibility for R3.H2.R3.H3

We reduce `Erdos1052.erdos_1052.R3.H2.R3.H3` into four hypotheses (`H1, H2, H3` proved; `H4` open):
- `H1`: `1 ≤ n.factorization 2` and `∀ p ∈ C(n), p % 4 = 3 ∧ Odd e_p ∧ 2 ≤ v_2(1 + p ^ e_p)`.
- `H2`: weighted prime-count bound `A(n).card + 2 * C(n).card ≤ n.factorization 2 + 1` and
  `(2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2`.
- `H3`: coprime cross-divisibility for every odd prime `q ∈ n.primeFactors.erase 2`.
- `H4`: uniform bound on `A(n).card` and `∑ p ∈ C(n), v_2(1 + p ^ e_p)` carrying these invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2

/-- `1 ≤ a` and `p % 4 = 3 ∧ Odd e_p ∧ 2 ≤ v_2(1 + p ^ e_p)` on the class `C(n)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 ∧
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
      p % 4 = 3 ∧ Odd (n.factorization p) ∧ 2 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Weighted 2-adic prime-count bound `A.card + 2 * C.card ≤ a + 1` and seed prime support
embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
      2 ≤ (1 + p ^ n.factorization p).factorization 2) →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      2 * (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤
      n.factorization 2 + 1 ∧
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2

/-- Coprime cross-divisibility of every odd prime power `q ^ e_q` (`q ∈ n.primeFactors.erase 2`). -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    ∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) *
          ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)

/-- Uniform bound on `A.card` and `∑ p ∈ C, v_2(1 + p ^ e_p)` carrying the weighted count bound,
seed prime embedding, and odd prime-power cross-divisibility. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      2 * (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤
      n.factorization 2 + 1 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) *
          ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤ B ∧
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨B, hB⟩ := h4
  refine ⟨B, fun n hpos hprod => ?_⟩
  obtain ⟨ha1, hC⟩ := h1 n hpos hprod
  obtain ⟨hwt, hsub⟩ := h2 n hpos hprod ha1 (fun p hp => (hC p hp).2.2)
  have hcross := h3 n hpos hprod ha1
  exact hB n hpos hprod ha1 hwt hsub hcross

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2
