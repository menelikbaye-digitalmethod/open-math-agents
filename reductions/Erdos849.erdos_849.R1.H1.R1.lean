import OMAReductions.R_Erdos849_erdos_849_R1

-- Reduction Erdos849.erdos_849.R1.H1.R1 of step Erdos849.erdos_849.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos849_erdos_849_R1_H1_R1

private def rowCoefficients (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).image n.choose

private def sharesCoefficient (m n : ℕ) : Prop :=
  (rowCoefficients m ∩ rowCoefficients n).Nonempty

private def witnessRows (N a : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => a ∈ rowCoefficients n)

def H1 : Prop :=
  ∀ B : ℕ, ∃ s : Finset ℕ, B < s.card ∧ (s : Set ℕ).Pairwise sharesCoefficient

def H2 : Prop :=
  ∀ t : ℕ, 5 ≤ t → ∃ B : ℕ, ∀ N : ℕ,
    (∀ a : ℕ, (witnessRows N a).card < t) →
    ∀ s : Finset ℕ, s ⊆ Finset.range N →
      (s : Set ℕ).Pairwise sharesCoefficient → s.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1.H1 := by
  classical
  intro hPairs hBound t ht
  obtain ⟨B, hB⟩ := hBound t ht
  obtain ⟨s, hs, hPairwise⟩ := hPairs B
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  have hLarge : ∃ a : ℕ, t ≤ (witnessRows N a).card := by
    by_contra! hSmall
    exact (not_le_of_gt hs) (hB N hSmall s hN hPairwise)
  obtain ⟨a, ha⟩ := hLarge
  refine ⟨a, witnessRows N a, ha, ?_⟩
  intro n hn
  have hm : a ∈ rowCoefficients n := (Finset.mem_filter.mp hn).2
  obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hm
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  exact ⟨k, hk₁, by omega, heq⟩

end OMA.R_Erdos849_erdos_849_R1_H1_R1
