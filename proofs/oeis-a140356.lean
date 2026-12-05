import OMAStatements.S_oeis_a140356
import Mathlib

namespace OMA.S_oeis_a140356
open Filter Topology
lemma summand_le (n m : ℕ) (hm : m≤n) : summand n m ≤ 0 := by
  have hc : (1:ℝ) ≤ (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have ht : (1:ℝ) ≤ (triangle n m : ℝ) := by
    unfold triangle
    split_ifs <;> exact_mod_cast Nat.factorial_pos _
  have hr : (1:ℝ) / (n.choose m : ℝ) ≤ 1 := by
    rw [div_le_one₀ (by positivity)]
    exact hc
  unfold summand
  linarith
lemma special_le (n : ℕ) (hn : 4≤n) : summand n 2 ≤ -1 := by
  have hc : (1:ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hr : (1:ℝ) / (n.choose 2 : ℝ) ≤ 1 := by
    rw [div_le_one₀ (by positivity)]
    exact hc
  have h : 2 ≤ n/2 := by omega
  have he : triangle n 2 = 2 := by simp [triangle,h]
  unfold summand
  rw [he]
  norm_num
  simp only [one_div] at hr
  linarith
lemma bound (n : ℕ) (hn : 4≤n) : rowSum n ≤ -1 := by
  unfold rowSum
  calc
    (∑ m ∈ Finset.range (n+1), summand n m) ≤
        ∑ m ∈ Finset.range (n+1), (if m=2 then (-1:ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro m hm
          by_cases h : m=2
          · subst m; simp only [if_true]; exact special_le n hn
          · simp only [h,if_false]; exact summand_le n m (by simp only [Finset.mem_range] at hm; omega)
    _ = -1 := by simp [show 2<n+1 by omega]
lemma disproof : ¬ (type_of% @OMA.S_oeis_a140356.main) := by
  intro h
  have he : ∀ᶠ n in atTop, -(1/2:ℝ) < rowSum n := h.eventually (Ioi_mem_nhds (by norm_num))
  have ht : ∀ᶠ n : ℕ in atTop, 4≤n := Filter.eventually_ge_atTop 4
  obtain ⟨n,hn,ht⟩ := (he.and ht).exists
  have hb := bound n ht
  linarith
end OMA.S_oeis_a140356

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a140356.main) := by
  exact OMA.S_oeis_a140356.disproof