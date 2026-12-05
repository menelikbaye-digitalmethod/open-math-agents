import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3
import Mathlib

/-!
# Cube-Threshold and Prime-Exponent Split (`R2`) for `Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R1.H1.R3.H2`

Decomposes the primitive repeated odd prime divisors `D1` of `2 ^ a + 1` in the `20 <= a` regime
into three disjoint regimes:
1. `H1`: large primitive prime divisors satisfying `2 ^ a + 1 < p ^ 3` (at most two such primes can
   divide `2 ^ a + 1`, making `H1` unconditionally provable with `K1 = 2`).
2. `H2`: small primitive prime divisors (`p ^ 3 <= 2 ^ a + 1`) appearing to exact square power
   (`n.factorization p = 2`).
3. `H3`: small primitive prime divisors (`p ^ 3 <= 2 ^ a + 1`) appearing to cube or higher power
   (`3 <= n.factorization p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3_H2_R2

/-- Large primitive divisors of `2 ^ a + 1` satisfying `2 ^ a + 1 < p ^ 3`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    20 ≤ a → 4 ≤ S.card →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧
      2 ^ a + 1 < p ^ 3)).card ≤ K1

/-- Small primitive divisors (`p ^ 3 <= 2 ^ a + 1`) appearing with exact exponent `2` in `n`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    20 ≤ a → 4 ≤ S.card →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧
      p ^ 3 ≤ 2 ^ a + 1 ∧ n.factorization p = 2)).card ≤ K2

/-- Small primitive divisors (`p ^ 3 <= 2 ^ a + 1`) appearing with exponent at least `3` in `n`. -/
def H3 : Prop :=
  ∃ K3 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    20 ≤ a → 4 ≤ S.card →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧
      p ^ 3 ≤ 2 ^ a + 1 ∧ 3 ≤ n.factorization p)).card ≤ K3

/-- Combines the large-prime, square-exponent, and higher-power bounds into the parent step. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨K1 + K2 + K3, fun n hn => ?_⟩
  dsimp only
  intro ha hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set a := n.factorization 2
  set D1 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)
  set A1 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧
    2 ^ a + 1 < p ^ 3)
  set A2 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧
    p ^ 3 ≤ 2 ^ a + 1 ∧ n.factorization p = 2)
  set A3 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧
    p ^ 3 ≤ 2 ^ a + 1 ∧ 3 ≤ n.factorization p)
  have hsub : D1 ⊆ A1 ∪ (A2 ∪ A3) := by
    intro p hp
    obtain ⟨hpR, hpd, hord, h2a⟩ := Finset.mem_filter.mp hp
    have hpf : p ∈ n.primeFactors := (Finset.mem_filter.mp hpR).1
    have hne1 : n.factorization p ≠ 1 := (Finset.mem_filter.mp hpR).2.2
    have hpos : 0 < n.factorization p := by
      rw [← Nat.support_factorization] at hpf
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpf)
    by_cases hgt : 2 ^ a + 1 < p ^ 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, hpd, hord, h2a, hgt⟩)
    · have hle : p ^ 3 ≤ 2 ^ a + 1 := Nat.le_of_not_lt hgt
      by_cases h2 : n.factorization p = 2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpR, hpd, hord, h2a, hle, h2⟩))
      · have h3 : 3 ≤ n.factorization p := by omega
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpR, hpd, hord, h2a, hle, h3⟩))
  have hcard1 : D1.card ≤ A1.card + (A2 ∪ A3).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard2 : (A2 ∪ A3).card ≤ A2.card + A3.card := Finset.card_union_le _ _
  have h1 : A1.card ≤ K1 := hK1 n hn ha hS4
  have h2 : A2.card ≤ K2 := hK2 n hn ha hS4
  have h3 : A3.card ≤ K3 := hK3 n hn ha hS4
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3_H2_R2
