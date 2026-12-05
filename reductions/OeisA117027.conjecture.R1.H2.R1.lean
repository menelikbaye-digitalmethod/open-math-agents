import OMAReductions.R_OeisA117027_conjecture_R1

-- Reduction OeisA117027.conjecture.R1.H2.R1 of step OeisA117027.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA117027_conjecture_R1_H2_R1

open Filter OeisA117027

def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (4 / 9 + ε) * (N : ℝ) ≤ (positiveCount N : ℝ)

def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (10 / 19 + ε) * (N : ℝ) ≤ (negativeCount N : ℝ)

private theorem count_sum_le (N : ℕ) : positiveCount N + negativeCount N ≤ N := by
  unfold positiveCount negativeCount
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    simp only [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
    rcases lt_trichotomy (a (n + 1)) 0 with h | h | h
    · simp [h, not_lt_of_ge h.le]
      omega
    · simp [h]
      omega
    · simp [h, not_lt_of_ge h.le]
      omega

theorem main : H1 → H2 → OMA.R_OeisA117027_conjecture_R1.H2 := by
  rintro ⟨εp, hεp, hp⟩ ⟨εn, hεn, hn⟩
  refine ⟨4 / 5 + 9 / 5 * εp, 9 / 10 - 19 / 10 * εn, ?_, ?_, ?_⟩
  · linarith
  · linarith
  have hEventually : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  filter_upwards [hp, hn, hEventually] with N hpN hnN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum : (positiveCount N : ℝ) + (negativeCount N : ℝ) ≤ N := by
    exact_mod_cast count_sum_le N
  have hneg_le : (negativeCount N : ℝ) ≤ N :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hsum
  have hneg_pos : (0 : ℝ) < negativeCount N :=
    lt_of_lt_of_le (mul_pos (by linarith) hNr) hnN
  have hneg_ne : negativeCount N ≠ 0 := by exact_mod_cast hneg_pos.ne'
  rw [ratioSeq, if_neg hneg_ne]
  constructor
  · apply (le_div_iff₀ hneg_pos).2
    have hmargin := mul_le_mul_of_nonneg_left hneg_le hεp.le
    linarith only [hpN, hsum, hmargin]
  · apply (div_le_iff₀ hneg_pos).2
    have hmargin := mul_le_mul_of_nonneg_left hneg_le hεn.le
    linarith only [hnN, hsum, hmargin]

end OMA.R_OeisA117027_conjecture_R1_H2_R1
