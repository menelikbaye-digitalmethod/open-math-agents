import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R2

open Filter Real

/-- Quantitative multicolor van der Waerden bound, in interval chromatic form. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ r : ℕ, (r : ℝ) ≤ 4 * (log (N : ℝ)) ^ 3 →
      ∀ c : ℕ → Fin r, ∃ i : Fin r,
        ¬ (↑((Finset.Icc 1 N).filter (fun n => c n = i)) : Set ℕ).IsAPOfLengthFree k

/-- Cover the interval greedily by translates of a progression-free set and
assign each point the color of the first translate containing it. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ S : Finset ℕ, S.Nonempty →
    S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
      ∃ r : ℕ, ∃ c : ℕ → Fin r,
        (r : ℝ) * S.card ≤ 4 * N * log (N : ℝ) ∧
        ∀ i : Fin r,
          (↑((Finset.Icc 1 N).filter (fun n => c n = i)) : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1.H1 := by
  intro ramsey cover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk
  filter_upwards [ramsey k hk, cover, eventually_ge_atTop 2] with N hR hC hN
  refine ⟨Finset.Icc 1 N, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, fun _ h => h, ?_⟩
  intro S hS hf
  have hcard : (Finset.Icc 1 N).card = N := by simp
  rw [hcard]
  by_cases hs : S.Nonempty
  · obtain ⟨r, c, hrc, hc⟩ := hC k S hs hS hf
    have hr : 4 * log (N : ℝ) ^ 3 < r := by
      by_contra! h
      obtain ⟨i, hi⟩ := hR r h c
      exact hi (hc i)
    have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    have hb := mul_le_mul_of_nonneg_right hr.le (show (0 : ℝ) ≤ S.card by positivity)
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    apply le_of_mul_le_mul_right _ hl
    nlinarith only [hb, hrc]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R2
