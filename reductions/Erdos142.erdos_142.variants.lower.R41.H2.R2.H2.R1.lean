import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2

/-! Transfer a relative progression bound from a finite test set by translation averaging. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1

open Filter Real
open scoped Pointwise

/-- Construct one finite test configuration at each scale with small relative
independence number for arithmetic progressions. Its size is unrestricted. -/
def H1 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ k : ℕ, 11 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ W : Finset ℕ, W.Nonempty ∧ W ⊆ Finset.Icc 1 N ∧
      ∀ S : Finset ℕ, S ⊆ W → (S : Set ℕ).IsAPOfLengthFree k →
        (S.card : ℝ) * log (N : ℝ) ^ (1 + e) ≤ W.card

/-- Average the overlap of an interval set with translates of a test set.
There are at most twice the interval length possible differences. Pulling
a largest overlap back to the test set preserves progression avoidance. -/
def H2 : Prop :=
  ∀ N k : ℕ, ∀ A W : Finset ℕ, A ⊆ Finset.Icc 1 N → W ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree k →
    ∃ S : Finset ℕ, S ⊆ W ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      A.card * W.card ≤ (2 * N) * S.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2.H2 := by
  classical
  rintro ⟨e, he, test⟩ overlap
  refine ⟨e, he, ?_⟩
  intro k hk
  have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (0 : ℝ))
  filter_upwards [test k hk, hl] with N hN hlog
  intro F hd hG hsub hf
  obtain ⟨W, hw, hW, htest⟩ := hN
  obtain ⟨S, hS, hs, hc⟩ := overlap N k (F.biUnion id) W hsub hW hf
  have hsize (G) (h : G ∈ F) : (id G).card = k * k := by
    obtain ⟨_, _, _, _, _, hg⟩ := hG G h
    exact hg
  have hcount : (F.biUnion id).card = F.card * (k * k) := by
    rw [Finset.card_biUnion hd, Finset.sum_congr rfl hsize]
    simp
  have htwo : 2 * F.card ≤ (F.biUnion id).card := by
    rw [hcount, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hh := (Nat.mul_le_mul_right W.card htwo).trans hc
  have hr : 2 * (F.card : ℝ) * W.card ≤ 2 * (N : ℝ) * S.card := by exact_mod_cast hh
  have hp := rpow_pos_of_pos (show 0 < log (N : ℝ) from hlog) (1 + e)
  have hb := mul_le_mul_of_nonneg_right hr hp.le
  have ht := mul_le_mul_of_nonneg_left (htest S hS hs) (show 0 ≤ 2 * (N : ℝ) by positivity)
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < W.card by exact_mod_cast hw.card_pos)
  nlinarith only [hb, ht]

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1
