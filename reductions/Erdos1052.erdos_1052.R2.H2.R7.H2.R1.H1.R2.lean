import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2

-- Outside the forced chain 5, 3, neither prime can divide a shifted factor.
def H1 : Prop :=
  ∀ (a h : ℕ) (S : Finset ℕ), 18 ≤ a → a % 4 = 2 → 4 ≤ h →
    let b := 2 ^ a * (19 ^ 2 * 181 ^ h)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    5 ∈ S ∧ 3 ∈ S ∧ ∀ p ∈ S, p ≠ 5 → p ≠ 3 → Nat.Coprime (1 + p) 15

-- After removing 3 and 5 the forced factors contribute 24/15 = 8/5.
def H2 : Prop :=
  ∀ h : ℕ, Even h → 4 ≤ h →
    {a : ℕ |
      let b := 2 ^ a * (19 ^ 2 * 181 ^ h)
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 4 = 2 ∧ 18 ≤ a ∧ ∃ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b ∧ p ≠ 3 ∧ p ≠ 5 ∧ Nat.Coprime (1 + p) 15) ∧
        4 * u * (∏ p ∈ T, (1 + p)) = 5 * b * ∏ p ∈ T, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1.H1 := by
  intro chain residual h he hh
  apply (residual h he hh).subset
  intro a ha
  obtain ⟨hm, hl, S, _, _, hp, eqn⟩ := ha
  obtain ⟨hf, ht, clean⟩ := chain a h S hl hm hh hp eqn
  have ht' : 3 ∈ S.erase 5 := Finset.mem_erase.mpr ⟨by decide, ht⟩
  refine ⟨hm, hl, (S.erase 5).erase 3, ?_, ?_⟩
  · intro p hpt
    obtain ⟨h3, hp'⟩ := Finset.mem_erase.mp hpt
    obtain ⟨h5, hs⟩ := Finset.mem_erase.mp hp'
    exact ⟨(hp p hs).1, (hp p hs).2, h3, h5, clean p hs h5 h3⟩
  · rw [← Finset.mul_prod_erase S (fun p => 1 + p) hf,
        ← Finset.mul_prod_erase S (fun p => p) hf,
        ← Finset.mul_prod_erase (S.erase 5) (fun p => 1 + p) ht',
        ← Finset.mul_prod_erase (S.erase 5) (fun p => p) ht'] at eqn
    linarith only [eqn]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2
