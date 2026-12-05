import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R2_H1_R1

open Finset
open scoped Classical

/-- Positive upper density of starts at which every prime divisor of every
term in the window divides its own central binomial coefficient once. -/
def H1 : Prop := ∀ N : ℕ, ∃ C : ℕ, ∀ L : ℕ, ∃ X > L,
    ∃ A : Finset ℕ, A ⊆ range X ∧ X ≤ C * A.card ∧
      ∀ a ∈ A, ∀ i < N, ∀ p : ℕ, p.Prime → p ∣ a+i+1 →
        p ∣ (a+i+1).centralBinom

/-- Starts spoiled by a repeated prime factor with insufficient carries have
density zero. For bounded primes use the fixed-prime estimate. The remaining
terms are multiples of large prime squares. -/
def H2 : Prop := ∀ N D : ℕ, ∃ L : ℕ, ∀ X > L, ∃ B : Finset ℕ,
    D * B.card ≤ X ∧ ∀ a < X, a ∉ B → ∀ i < N, ∀ p : ℕ, p.Prime →
      2 ≤ (a+i+1).factorization p →
      (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R2.H1 := by
  intro first repeated D
  refine ⟨0, fun N => ?_⟩
  obtain ⟨C, dense⟩ := first N
  obtain ⟨L, sparse⟩ := repeated N (2*C)
  obtain ⟨X, hX, A, hA, sizeA, goodA⟩ := dense L
  obtain ⟨B, sizeB, goodB⟩ := sparse X hX
  obtain ⟨a, ha, hb⟩ : ∃ a ∈ A, a ∉ B := by
    apply Finset.not_subset.mp
    intro sub
    have := Nat.mul_le_mul_left C (card_le_card sub)
    rw [Nat.mul_assoc] at sizeB
    omega
  refine ⟨a, ∅, by simp, ?_⟩
  intro i hi _ p hp _
  let n := a+i+1
  change n.factorization p ≤ n.centralBinom.factorization p
  by_cases high : 2 ≤ n.factorization p
  · exact goodB a (mem_range.mp (hA ha)) hb i hi p hp high
  by_cases pos : 1 ≤ n.factorization p
  · have dn : p ∣ n := by
      simpa using (hp.pow_dvd_iff_le_factorization (show n ≠ 0 by dsimp [n]; omega)).mpr pos
    have dc : p^1 ∣ n.centralBinom := by simpa using goodA a ha i hi p hp dn
    have := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (Nat.centralBinom_pos n))).mp dc
    omega
  · omega

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R2_H1_R1
