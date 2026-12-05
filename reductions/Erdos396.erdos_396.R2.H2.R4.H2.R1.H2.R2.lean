import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2

open Finset
open scoped BigOperators

/-- Count progression endpoints whose preceding block avoids every marked product. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∃ T : ℕ,
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((Icc 1 T).filter fun t => ∀ u ∈ Ico (M * t - (k + 1)) (M * t),
        ¬ ∃ p ∈ u.primeFactors, B < p ∧ ∀ d ∈ p.digits (u / p), 2 * d < p).card

/-- Partition endpoints with an empty preceding block by consecutive marks. -/
def H2 : Prop :=
  ∀ (M T w : ℕ) (s : Finset ℕ), w < M → s ⊆ Icc 1 (M * T) →
    let marks := insert 0 (insert (M * T) s)
    let gaps := (marks ×ˢ marks).filter fun ab =>
      ab.1 < ab.2 ∧ ∀ c ∈ marks, ab.1 < c → ab.2 ≤ c
    ((Icc 1 T).filter fun t => ∀ u ∈ Ico (M * t - w) (M * t), u ∉ s).card =
      ∑ ab ∈ gaps, (ab.2 / M - (ab.1 + w) / M)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1.H2 := by
  classical
  intro sieve partition k
  obtain ⟨B, hB, hs⟩ := sieve k
  refine ⟨B, hB, ?_⟩
  intro M hM hp
  obtain ⟨T, hT⟩ := hs M hM hp
  let s := (Icc 1 (M * T)).filter fun u =>
    ∃ p ∈ u.primeFactors, B < p ∧ ∀ d ∈ p.digits (u / p), 2 * d < p
  have he := partition M T (k + 1) s hM (filter_subset _ _)
  refine ⟨T, ?_⟩
  dsimp only at he ⊢
  refine lt_of_lt_of_le ?_ he.le
  apply lt_of_lt_of_le hT
  apply card_le_card
  intro t ht
  obtain ⟨ht, hu⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht, fun u hmem hmark => hu u hmem (mem_filter.mp hmark).2⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2
