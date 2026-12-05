import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2

/-- The cubic shift supplies 43 on the left of the balance equation. -/
def H1 : Prop :=
  ∀ (C a : ℕ) (S : Finset ℕ), Odd C → (7*43).Coprime C →
    let b := 2^a * (7^3*C)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    (∀ p ∈ S, p.Prime) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p → 43 ∈ S

/-- After removing 43, the remaining shifts must avoid a second factor of 43. -/
def H2 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7*43*601*1201).Coprime C →
    {a : ℕ | let b := 2^a * (7^3*C)
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ T : Finset ℕ, 3 ≤ T.card ∧ 43 ∉ T ∧ T ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b) ∧
               u * (44 * ∏ p ∈ T, (1+p)) = (2*b) * (43 * ∏ p ∈ T, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18.H2 := by
  intro force finite C oddC powerful cop
  apply (finite C oddC powerful cop).subset
  intro a ha
  obtain ⟨lo,S,card,sub,pr,bal⟩ := ha
  have mem := force C a S oddC (cop.coprime_dvd_left (by decide : 7*43 ∣ 7*43*601*1201))
    (fun p hp => (pr p hp).1) bal
  refine ⟨lo,S.erase 43,?_,Finset.notMem_erase _ _,?_,?_,?_⟩
  · rw [Finset.card_erase_of_mem mem]
    omega
  · exact fun _ h => sub (Finset.mem_of_mem_erase h)
  · exact fun p h => pr p (Finset.mem_of_mem_erase h)
  · have shifted := Finset.mul_prod_erase S (fun p : ℕ => 1+p) mem
    have plain := Finset.mul_prod_erase S (fun p : ℕ => p) mem
    change 44 * _ = _ at shifted
    rw [shifted, plain]
    exact bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2
