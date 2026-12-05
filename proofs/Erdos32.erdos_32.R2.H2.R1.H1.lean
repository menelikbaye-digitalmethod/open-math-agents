import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R1.H1 := by
  rintro ⟨B, hB1, ⟨K₀, hK⟩, hM⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k a ha
    exact Finset.mem_Ico.mpr (hB1 k a ha)
  · rw [Filter.eventually_atTop]
    refine ⟨K₀, fun k hk n hn => ?_⟩
    rw [Finset.mem_Ico] at hn
    by_cases hp : n.Prime
    · exact ⟨n, hp, Or.inl rfl⟩
    · obtain ⟨p, hp', j, hj, a, ha, he⟩ := hK k hk n hn.1 hn.2 hp
      exact ⟨p, hp', Or.inr ⟨j, hj, a, ha, he⟩⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM'⟩ := exists_nat_ge (1 / c)
    obtain ⟨K, hK'⟩ := hM (M + 1) (by omega)
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have h1n := hK' k hk
    generalize (∑ j ∈ Finset.range (k + 1), (B j).card) = S at h1n ⊢
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : ((M : ℝ) + 1) * (S : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast h1n
    have h2 : 1 ≤ c * ((M : ℝ) + 1) := by
      have := (div_le_iff₀ hc).mp hM'
      nlinarith
    have hS0 : (0 : ℝ) ≤ S := by positivity
    nlinarith
