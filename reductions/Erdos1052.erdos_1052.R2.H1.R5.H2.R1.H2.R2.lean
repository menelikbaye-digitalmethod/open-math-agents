import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R5.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R5.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2

def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ p ∈ R₁ ∪ R₃, p ≤ P

def H2 : Prop :=
  ∀ P : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    (∀ p ∈ R₁ ∪ R₃, p ≤ P) →
    ∀ p ∈ R₁ ∪ R₃, n.factorization p ≤ E

lemma bounded_product (S : Finset ℕ) (v : ℕ → ℕ) (P E : ℕ)
    (hp : ∀ p ∈ S, p ≤ P) (he : ∀ p ∈ S, v p ≤ E) :
    (∏ p ∈ S, p ^ v p) ≤ (P + 1) ^ (E * (P + 1)) := by
  have hsub : S ⊆ Finset.range (P + 1) := fun p h =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hp p h))
  have hc : S.card ≤ P + 1 := by simpa using Finset.card_le_card hsub
  calc
    _ ≤ ∏ p ∈ S, (P + 1) ^ E := by
      apply Finset.prod_le_prod'
      intro p h
      exact (Nat.pow_le_pow_left (Nat.le_succ_of_le (hp p h)) _).trans
        (Nat.pow_le_pow_right (by omega) (he p h))
    _ = (P + 1) ^ (E * S.card) := by simp [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left E hc)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1.H2 := by
  rintro ⟨P, hp⟩ hexp
  obtain ⟨E, he⟩ := hexp P
  refine ⟨(P + 1) ^ (E * (P + 1)), (P + 1) ^ (E * (P + 1)), ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd ha hb
  have hP := hp n hn hs h3 hv3 hv2 hc hval hd ha hb
  have hE := he n hn hs h3 hv3 hv2 hc hval hd ha hb hP
  constructor
  · exact bounded_product _ _ P E (fun p h => hP p (Finset.mem_union_left _ h))
      (fun p h => hE p (Finset.mem_union_left _ h))
  · exact bounded_product _ _ P E (fun p h => hP p (Finset.mem_union_right _ h))
      (fun p h => hE p (Finset.mem_union_right _ h))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R2
