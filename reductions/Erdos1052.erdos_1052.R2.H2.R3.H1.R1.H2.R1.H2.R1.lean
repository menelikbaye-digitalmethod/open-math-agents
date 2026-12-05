import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped BigOperators Classical

-- Two simple children in an odd part of length at least three leave a core factor.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => (S.filter (fun r => r ∣ 1+p)).card
      (S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1+p)) ∧ d p = 2)).card ≤ K

-- Count vertices with three distinct simple children, without weighting by degree.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => (S.filter (fun r => r ∣ 1+p)).card
      (S.filter (fun p => 3 ≤ d p)).card ≤ K

-- Bound the number of distinct simple children of a single vertex.
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let d := fun p : ℕ => (S.filter (fun r => r ∣ 1+p)).card
      ∀ p ∈ S, d p ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H2 := by
  classical
  intro pair triple degree c hc hrep
  obtain ⟨A,hA⟩ := pair c hc hrep
  obtain ⟨B,hB⟩ := triple c hc hrep
  obtain ⟨D,hD⟩ := degree c hc hrep
  refine ⟨A+B*D, ?_⟩
  intro a S
  dsimp only
  intro ha hs hI hp eqn
  let d (p : ℕ) := (S.filter fun r => r ∣ 1+p).card
  let hi (p : ℕ) := 3 ≤ cardFactors (ordCompl[2] (1+p))
  let T := S.filter hi
  let E := S.filter (fun p => hi p ∧ d p = 2)
  let G := S.filter (fun p => 3 ≤ d p)
  have ecard : E.card ≤ A := hA a S ha hs hI hp eqn
  have gcard : G.card ≤ B := hB a S ha hs hI hp eqn
  have deg : ∀ p ∈ S, d p ≤ D := hD a S ha hs hI hp eqn
  change (∑ p ∈ T, (d p - 1)) ≤ A+B*D
  calc
    _ ≤ ∑ p ∈ S, ((if p ∈ E then 1 else 0) + (if p ∈ G then D else 0)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p h
      change (if hi p then d p - 1 else 0) ≤ (if p ∈ E then 1 else 0) + (if p ∈ G then D else 0)
      have hdeg := deg p h
      by_cases hh : hi p
      · rw [if_pos hh]
        by_cases hg : 3 ≤ d p
        · have hm : p ∈ G := Finset.mem_filter.mpr ⟨h,hg⟩
          rw [if_pos hm]
          omega
        · by_cases he : d p = 2
          · have hm : p ∈ E := Finset.mem_filter.mpr ⟨h,hh,he⟩
            rw [if_pos hm, he]
            omega
          · omega
      · rw [if_neg hh]
        exact Nat.zero_le _
    _ = E.card + G.card * D := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hE : S.filter (fun p => p ∈ E) = E := by ext p; simp [E,and_left_comm]
      have hG : S.filter (fun p => p ∈ G) = G := by ext p; simp [G,and_left_comm]
      simp [hE,hG]
    _ ≤ _ := Nat.add_le_add ecard (Nat.mul_le_mul_right _ gcard)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1
