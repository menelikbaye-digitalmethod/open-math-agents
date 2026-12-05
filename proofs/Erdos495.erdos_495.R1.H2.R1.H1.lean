import OMAReductions.R_Erdos495_erdos_495_R1_H2_R1
import Mathlib

/-!
# Step `Erdos495.erdos_495.R1.H2.R1.H1`

The sequence `n ‖nα‖ ‖nβ‖` is nonnegative and, by the integer-threshold form, frequently at
most `1/m` for every `m ≥ 1`. Hence every eventual lower bound is at most `0`, so the
`liminf` is at most `0`, and it is at least `0`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos495_erdos_495_R1_H2_R1.H1 := by
  intro h α β h1 h2 h3 h4
  have hmain := h α β h1 h2 h3 h4
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β) :=
    fun n => mul_nonneg (mul_nonneg (by positivity) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _)
  have hfreq : ∀ m : ℕ, 1 ≤ m → ∃ᶠ n : ℕ in atTop,
      (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β) ≤ 1 / (m : ℝ) := by
    intro m hm
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨n, hn, hle⟩ := hmain m M hm
    refine ⟨n, hn, ?_⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [le_div_iff₀ hm0]
    linarith
  apply le_antisymm
  · apply Filter.liminf_le_of_le (isBoundedUnder_of_eventually_ge (Eventually.of_forall hnn))
    intro b hb
    by_contra hcon
    push Not at hcon
    obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / b)
    obtain ⟨n, hn1, hn2⟩ := ((hfreq (m0 + 1) (by omega)).and_eventually hb).exists
    have hm : (0 : ℝ) < ((m0 + 1 : ℕ) : ℝ) := by positivity
    have : 1 / ((m0 + 1 : ℕ) : ℝ) < b := by
      rw [div_lt_iff₀ hm]
      rw [div_lt_iff₀ hcon] at hm0
      push_cast
      nlinarith
    linarith
  · exact Filter.le_liminf_of_le
      (IsCoboundedUnder.of_frequently_le (hfreq 1 le_rfl)) (Eventually.of_forall hnn)
