import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3

/-!
# Rational abundancy splitting across `A`/`C` and reduction to bounding `n.factorization 2` for R3.H2.R3.H3

We reduce `Erdos1052.erdos_1052.R3.H2.R3.H3` into four hypotheses (`H1, H2, H3` proved; `H4` open):
- `H1`: `1 ≤ n.factorization 2`, exact rational abundancy factorization over `2`, `A(n)`, `C(n)`,
  and lower bound `(4 / 3 : ℚ)` on the odd abundancy product.
- `H2`: strict upper bounds `< 2` on the odd abundancy product, on `A(n)`, and on `C(n)`.
- `H3`: both `A(n).card ≤ n.factorization 2 + 1` and `∑ p ∈ C(n), v_2(1 + p ^ e_p) ≤ n.factorization 2 + 1`.
- `H4`: uniform bound `n.factorization 2 ≤ K` carrying these rational abundancy bounds.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3

/-- `1 ≤ a`, exact rational abundancy factorization across `2`, `A(n)`, `C(n)`, and lower bound `4 / 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    let A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
    let C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
    1 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (4 / 3 : ℚ) ≤
      (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹))

/-- Strict upper bounds `< 2` on the combined odd abundancy product and on each of `A(n)` and `C(n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    let A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
    let C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 ∧
    (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 ∧
    (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2

/-- Both `A(n).card` and `∑ p ∈ C(n), v_2(1 + p ^ e_p)` are bounded by `n.factorization 2 + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card ≤
      n.factorization 2 + 1 ∧
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
      (1 + p ^ n.factorization p).factorization 2 ≤ n.factorization 2 + 1

/-- Uniform bound on `n.factorization 2` carrying the rational abundancy bounds across `A` and `C`. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    let A := n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))
    let C := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1))
    1 ≤ n.factorization 2 →
    (4 / 3 : ℚ) ≤
      (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) *
      (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    (∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 →
    (∏ p ∈ C, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 →
    n.factorization 2 ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨K, hK⟩ := h4
  refine ⟨K + 1, fun n hpos hprod => ?_⟩
  obtain ⟨ha1, hrat, h43⟩ := h1 n hpos hprod
  obtain ⟨_, hAlt2, hClt2⟩ := h2 n hpos ha1 hrat
  obtain ⟨hA_le, hC_le⟩ := h3 n hpos hprod ha1
  have haK := hK n hpos hprod ha1 h43 hAlt2 hClt2
  exact ⟨by omega, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3
