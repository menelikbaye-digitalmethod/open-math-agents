import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R7.H1.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1

-- A squarefree product coprime to the multiplier cannot supply the same
-- prime to two factors on the opposite side of a balance equation.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (d u v : ℕ), (∀ p ∈ S, p.Prime ∧ ¬ p ∣ d) →
    u * v = d * (∏ p ∈ S, p) →
    ∀ p ∈ S, p ∣ v → ¬ p ∣ u

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun p => ¬ 3 ∣ p+1)).card ≤
        (S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ (2^a + 1) * U)).card + K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1.H2 := by
  intro disjoint cover c odd powerful outside
  obtain ⟨K, bound⟩ := cover c odd powerful outside
  refine ⟨K, ?_⟩
  intro a S ha hcard hrange hp E
  let u := (2^a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
  have hd (p : ℕ) (h : p ∈ S) : p.Prime ∧ ¬ p ∣ 2 * (2^a * c) := by
    refine ⟨(hp p h).1, ?_⟩
    intro hdvd
    rcases (hp p h).1.dvd_mul.mp hdvd with ht | ht
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) ht
      have hlo := (Finset.mem_Icc.mp (hrange h)).1
      omega
    · exact (hp p h).2 ht
  have excl := disjoint S _ u _ hd E
  let G := S.filter (fun p => ¬ 3 ∣ p+1)
  have sub : (S.filter (fun p => ¬ 3 ∣ p+1 ∧ ∃ q ∈ S, p ∣ q+1)) ⊆
      G.filter (fun p => ¬ p ∣ u) := by
    intro p h
    obtain ⟨hs, hg, q, hq, hdiv⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,hg⟩,
      excl p hs (hdiv.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hq))⟩
  have b := bound a S ha hcard hrange hp E
  change G.card ≤ (S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ u)).card + K at b
  have split := G.card_filter_add_card_filter_not (fun p => p ∣ u)
  have same : G.filter (fun p => p ∣ u) = S.filter (fun p => ¬ 3 ∣ p+1 ∧ p ∣ u) := by
    ext p
    simp [G, and_assoc]
  rw [same] at split
  have count := Finset.card_le_card sub
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1
