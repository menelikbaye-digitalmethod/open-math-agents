import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1_H2_R1
import Mathlib

namespace OMAE12

lemma aux (c : ℕ → ℕ) (M : ℕ)
    (hM : ∀ K, ∑ k ∈ Finset.range K, c k * 2 ^ (K - k) ≤ M * 2 ^ K) :
    Summable (fun k => (c k : ℝ) / (2 ^ k : ℝ)) := by
  apply summable_of_sum_range_le (c := (M : ℝ)) (fun k => by positivity)
  intro K
  have hR : ((∑ k ∈ Finset.range K, c k * 2 ^ (K - k) : ℕ) : ℝ) ≤ ((M * 2 ^ K : ℕ) : ℝ) := by
    exact_mod_cast hM K
  push_cast at hR
  have hpos : (0 : ℝ) < 2 ^ K := by positivity
  have heq : (∑ k ∈ Finset.range K, (c k : ℝ) / 2 ^ k) * 2 ^ K =
      ∑ k ∈ Finset.range K, (c k : ℝ) * 2 ^ (K - k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have h2 : (2 : ℝ) ^ K = 2 ^ (K - k) * 2 ^ k := by
      rw [← pow_add]; congr 1; omega
    have hk0 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [h2, mul_comm ((2 : ℝ) ^ (K - k)), ← mul_assoc, div_mul_cancel₀ _ hk0]
  exact le_of_mul_le_mul_right (by rw [heq]; exact hR) hpos

end OMAE12

theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.H1 := by
  intro h A hA
  obtain ⟨M, hM⟩ := h A (fun a ha b hb c hc hab hbc hdiv =>
    hbc.ne (hA.2 a ha b hb c hc hdiv hab (hab.trans hbc)))
  exact OMAE12.aux _ M hM
