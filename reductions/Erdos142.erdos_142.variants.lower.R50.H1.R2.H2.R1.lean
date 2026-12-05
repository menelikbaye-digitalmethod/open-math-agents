import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1

open Filter Real

/-- Quantitative Szemerédi threshold at reciprocal density m. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ N m : ℕ, 0 < m →
    (2 + log (m : ℝ)) ^ C ≤ log (N : ℝ) →
    ∀ A ⊆ Finset.range N, N ≤ m * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Uniform comparison of the iterated logarithm with the logarithm. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m →
    (m : ℝ) ≤ log (N : ℝ) ^ 4 → (2 + log (m : ℝ)) ^ C ≤ log (N : ℝ)

/-- A largest color class carries at least the average number of points. -/
def H3 : Prop :=
  ∀ N m : ℕ, 0 < m → ∀ color : ℕ → Fin m, ∃ c : Fin m,
    N ≤ m * ((Finset.range N).filter fun x => color x = c).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2.H2 := by
  intro density growth fiber k hk _
  obtain ⟨C, hC⟩ := density k hk
  filter_upwards [growth C] with N hN
  intro m hm hlog color
  obtain ⟨c, hc⟩ := fiber N m hm color
  obtain ⟨a, d, hd, h⟩ := hC N m hm (hN m hm hlog) _ (Finset.filter_subset _ _) hc
  have ha : color a = c := by simpa using (Finset.mem_filter.mp (h 0 (by omega))).2
  refine ⟨a, d, hd, ?_⟩
  intro i hi
  obtain ⟨hin, heq⟩ := Finset.mem_filter.mp (h i hi)
  exact ⟨Finset.mem_range.mp hin, heq.trans ha.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1
