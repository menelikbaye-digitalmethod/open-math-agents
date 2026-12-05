import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1
import Mathlib.NumberTheory.Multiplicity

-- Credit: @proxical
-- uses note #281562

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1_H2_R1

private lemma seed_five_valuation {a : ℕ} (ha : a % 4 = 2) :
    (2 ^ a + 1 : ℕ).factorization 5 = 1 + padicValNat 5 (a / 2) := by
  have hodd : Odd (a / 2) := ⟨a / 4, by omega⟩
  have hpow : (2 : ℕ) ^ a = 4 ^ (a / 2) := by
    change 2 ^ a = (2 ^ 2 : ℕ) ^ (a / 2)
    rw [← pow_mul]
    exact congrArg (fun k : ℕ => (2 : ℕ) ^ k) (by omega)
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Nat.factorization_def _ (by decide : Nat.Prime 5), hpow]
  have h := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1)
    (by decide : Odd 5) (by decide) (by decide) hodd
  rw [one_pow, show (4 : ℕ) + 1 = 5 by decide, padicValNat.self (by decide : 1 < 5)] at h
  exact h

-- Control the exponent of 5 only when 5 occurs in the repeated part of the seed.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ a + 1
    4 ≤ S.card → 6 ≤ a → a % 4 = 2 → 5 ∣ n → ¬ 3 ∣ z →
    a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    z.primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ z.primeFactors, z.factorization p ≠ 1 → p ^ 2 ∣ n) →
    5 ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1) →
    padicValNat 5 (a / 2) ≤ K

-- Control the product of the repeated prime powers at primes other than 5.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ a + 1
    let F := z.primeFactors.filter (fun p => z.factorization p ≠ 1)
    4 ≤ S.card → 6 ≤ a → a % 4 = 2 → 5 ∣ n → ¬ 3 ∣ z →
    a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    z.primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ z.primeFactors, z.factorization p ≠ 1 → p ^ 2 ∣ n) →
    F.Nonempty → (∏ p ∈ F.erase 5, p ^ z.factorization p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1.H2 := by
  rintro ⟨K, hK⟩ ⟨B, hB⟩
  refine ⟨5 ^ (1 + K) * B, fun n hn => ?_⟩
  dsimp only
  intro hS ha ha4 h5n h3z hsum hsub hsq hF
  let z := 2 ^ n.factorization 2 + 1
  let F := z.primeFactors.filter (fun p => z.factorization p ≠ 1)
  change (∏ p ∈ F, p ^ z.factorization p) ≤ 5 ^ (1 + K) * B
  have hrest : (∏ p ∈ F.erase 5, p ^ z.factorization p) ≤ B :=
    hB n hn hS ha ha4 h5n h3z hsum hsub hsq hF
  by_cases h5 : 5 ∈ F
  · have hv := hK n hn hS ha ha4 h5n h3z hsum hsub hsq h5
    have hfive : (5 : ℕ) ^ z.factorization 5 ≤ 5 ^ (1 + K) := by
      change (5 : ℕ) ^ (2 ^ n.factorization 2 + 1 : ℕ).factorization 5 ≤ 5 ^ (1 + K)
      rw [seed_five_valuation ha4]
      exact pow_le_pow_right' (by decide : 1 ≤ (5 : ℕ)) (Nat.add_le_add_left hv 1)
    rw [← Finset.mul_prod_erase F (fun p => p ^ z.factorization p) h5]
    exact Nat.mul_le_mul hfive hrest
  · rw [Finset.erase_eq_of_notMem h5] at hrest
    have hpos : 0 < (5 : ℕ) ^ (1 + K) := pow_pos (by decide) _
    calc
      (∏ p ∈ F, p ^ z.factorization p) ≤ 1 * B := by simpa only [one_mul] using hrest
      _ ≤ 5 ^ (1 + K) * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hpos)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R1_H2_R1
