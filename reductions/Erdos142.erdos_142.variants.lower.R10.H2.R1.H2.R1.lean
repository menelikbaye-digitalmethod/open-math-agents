import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1

/-! Iterating affine density increments bounds the density times the squared logarithm. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1

open Real Filter

/-- A density increment on a progression of length at least the square root
of the ambient scale, above a length-dependent inverse-log-squared threshold. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree k →
    C < ((A.card : ℝ) / N) * (log N) ^ 2 →
    ∃ M a d : ℕ, 0 < M ∧ M < N ∧ 0 < d ∧ log N ≤ 2 * log M ∧
      4 * ((A.card : ℝ) / N) ≤
        (((Finset.Icc 1 M).filter (fun i => a + d * i ∈ A)).card : ℝ) / M

/-- Pulling back along a nonconstant affine progression preserves avoidance. -/
def H2 : Prop :=
  ∀ (k a d M : ℕ) (A : Finset ℕ), 0 < d → (A : Set ℕ).IsAPOfLengthFree k →
    (((Finset.Icc 1 M).filter (fun i => a + d * i ∈ A)) : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1.H2 := by
  classical
  intro increment pullback
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro k hk hodd
  obtain ⟨C, hC, step⟩ := increment k hk hodd
  have bound (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
      (hf : (A : Set ℕ).IsAPOfLengthFree k) :
      ((A.card : ℝ) / N) * (log N) ^ 2 ≤ C := by
    induction N using Nat.strong_induction_on generalizing A with
    | h N ih =>
      by_contra! bad
      obtain ⟨M, a, d, hM, hlt, hd, hlen, hgain⟩ := step N A hA hf bad
      have hs := ih M hlt _ (Finset.filter_subset _ _) (pullback k a d M A hd hf)
      have hNlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      have hMlog : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
      have hsq : (log N) ^ 2 ≤ 4 * (log M) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hlen) (show 0 ≤ 2 * log M + log N by positivity)]
      have hfirst := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (A.card : ℝ) / N by positivity)
      have hsecond := mul_le_mul_of_nonneg_right hgain (sq_nonneg (log (M : ℝ)))
      linarith
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [grow.eventually (eventually_ge_atTop C), eventually_ge_atTop 2] with N hlarge hN
  intro F hdisj htrip hfree
  have hsub := Finset.biUnion_subset.mpr (fun T hT => (htrip T hT).1)
  have hb := bound N _ hsub hfree
  have hc : F.card ≤ (F.biUnion id).card := by
    rw [Finset.card_biUnion hdisj]
    calc
      F.card = ∑ _T ∈ F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun T hT => by
        have h := (htrip T hT).2.card
        have ht : T.card = 3 := by exact_mod_cast (by simpa using h : (T.card : ℕ∞) = 3)
        change 1 ≤ T.card
        omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hg : C ≤ log (N : ℝ) ^ (1 / 2 : ℝ) := hlarge
  have hcancel : ((F.biUnion id).card : ℝ) / N * log N ^ (1 + (1 / 2 : ℝ)) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hl (1 / 2 : ℝ))
    rw [mul_assoc, ← rpow_add hl, show (1 + (1 / 2 : ℝ)) + 1 / 2 = 2 by norm_num,
      rpow_two, one_mul]
    exact hb.trans hg
  apply le_trans (Nat.cast_le.mpr hc)
  apply (le_div_iff₀ (rpow_pos_of_pos hl _)).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ hn, one_mul] at hcancel
  exact hcancel

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1
