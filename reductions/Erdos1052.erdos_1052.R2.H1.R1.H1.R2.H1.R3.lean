import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

/-!
# Rational abundancy extraction at `2` and simple-prime subcriticality for R2.H1.R1.H1.R2.H1

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1` into three steps:
- `H1`: exact rational abundancy factorization isolating `2 ^ a` and lower bound `(32 / 17 : ℚ)`
  on `∏_{p ∈ n.primeFactors.erase 2} (1 + p ^ (-e_p))` (from `4 ≤ a`).
- `H2`: strict upper bound `< 2` on both the odd abundancy product and the simple-prime product
  `∏_{p ∈ S} (1 + (p : ℚ)⁻¹)`.
- `H3`: uniform bound on `Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1)` carrying these rational bounds.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3

/-- Exact rational abundancy factorization at `2 ^ a` (`4 ≤ a`) and lower bound `32 / 17`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Strict upper bound `< 2` on the odd abundancy product and on the simple-prime product `∏_{p ∈ S}`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 ∧
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2

/-- Uniform bound on `Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1)` carrying rational abundancy
bounds `32 / 17 ≤ prod < 2` and `∏_{p ∈ S} (1 + p⁻¹) < 2`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ a.factorization 2 →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 →
    (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1) ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha4 hev
  obtain ⟨hrat, h32⟩ := h1 n hn ha4
  obtain ⟨hlt2, hSlt2⟩ := h2 n hn ha4 hrat
  exact hA n hn hS hR ha4 hev h32 hlt2 hSlt2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3
