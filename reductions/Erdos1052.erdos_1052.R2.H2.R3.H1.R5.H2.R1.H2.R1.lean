import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1_H2_R1

-- Bound the number of contributing predecessors.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ T : Finset ℕ,
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let D := c * ∏ p ∈ T, p
      let F := ordCompl[2] σ * ∏ p ∈ T, ordCompl[2] (1 + p)
      let X := D / D.gcd F
      let Y := F / D.gcd F
      let Q := Y.primeFactors
      let V := T ∪ Q
      let w := σ.factorization 2 + ∑ p ∈ V, (1 + p).factorization 2
      ¬ X.Prime →
      (∀ p ∈ X.primeFactors, p ∣ c ∨
        ∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+p → r ∣ c) →
      6 ≤ w → X = 2 ^ (w - 1) + 1 →
      (∀ p ∈ T, p = 3 ∨ ordCompl[2] (1 + p) ≠ 1) →
      (∀ q ∈ Q, 3 < q ∧ ordCompl[2] (1 + q) = 1) →
      Y = (∏ q ∈ Q, q) → Disjoint T Q →
      4 ≤ V.card → V ⊆ Finset.Icc 3 (X * σ) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (X - 1) * c) → 
      (T.filter fun p => ∃ q ∈ Q, q ∉ σ.primeFactors ∧ q ∣ 1 + p).card ≤ K

-- Bound the number of distinct residual factors at one predecessor.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ T : Finset ℕ,
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let D := c * ∏ p ∈ T, p
      let F := ordCompl[2] σ * ∏ p ∈ T, ordCompl[2] (1 + p)
      let X := D / D.gcd F
      let Y := F / D.gcd F
      let Q := Y.primeFactors
      let V := T ∪ Q
      let w := σ.factorization 2 + ∑ p ∈ V, (1 + p).factorization 2
      ¬ X.Prime →
      (∀ p ∈ X.primeFactors, p ∣ c ∨
        ∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+p → r ∣ c) →
      6 ≤ w → X = 2 ^ (w - 1) + 1 →
      (∀ p ∈ T, p = 3 ∨ ordCompl[2] (1 + p) ≠ 1) →
      (∀ q ∈ Q, 3 < q ∧ ordCompl[2] (1 + q) = 1) →
      Y = (∏ q ∈ Q, q) → Disjoint T Q →
      4 ≤ V.card → V ⊆ Finset.Icc 3 (X * σ) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (X - 1) * c) → 
      ∀ p ∈ T, (Q.filter fun q => q ∉ σ.primeFactors ∧ q ∣ 1 + p).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1.H2 := by
  classical
  intro hcount hlocal c hc he
  obtain ⟨a, ha⟩ := hcount c hc he
  obtain ⟨b, hb⟩ := hlocal c hc he
  refine ⟨a * b, ?_⟩
  intro T
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let D := c * ∏ p ∈ T, p
  let F := ordCompl[2] σ * ∏ p ∈ T, ordCompl[2] (1 + p)
  let Q := (F / D.gcd F).primeFactors
  let A := T.filter fun p => ∃ q ∈ Q, q ∉ σ.primeFactors ∧ q ∣ 1 + p
  let B := fun p : ℕ => Q.filter fun q => q ∉ σ.primeFactors ∧ q ∣ 1 + p
  dsimp only
  intro hn hs hw hx ht hq hy hd hv hi hp
  have hA : A.card ≤ a := ha T hn hs hw hx ht hq hy hd hv hi hp
  have hB : ∀ p ∈ T, (B p).card ≤ b := hb T hn hs hw hx ht hq hy hd hv hi hp
  have sub : (Q.filter fun q => q ∉ σ.primeFactors ∧ ∃ p ∈ T, q ∣ 1 + p) ⊆
      A.biUnion B := by
    intro q h
    obtain ⟨hqQ, hσ, p, hpT, hdiv⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpT, q, hqQ, hσ, hdiv⟩,
      Finset.mem_filter.mpr ⟨hqQ, hσ, hdiv⟩⟩
  calc
    _ ≤ (A.biUnion B).card := Finset.card_le_card sub
    _ ≤ ∑ p ∈ A, (B p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ A, b := Finset.sum_le_sum fun p h => hB p (Finset.mem_filter.mp h).1
    _ = A.card * b := by simp
    _ ≤ a * b := Nat.mul_le_mul_right _ hA

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1_H2_R1
