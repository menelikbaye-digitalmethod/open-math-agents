import OMAReductions.R_Erdos950_erdos_950_parts_i_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_i_R1.H1 := by
  rintro ⟨hlo, hhi⟩
  have hf : ∀ n : ℕ, ((∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) : ℚ) : ℝ)
      = Erdos950.f n := by
    intro n
    unfold Erdos950.f
    push_cast
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp [Nat.prime_iff]
  have hlo' : ∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop,
      (((1 - 1 / (m : ℝ)) : ℝ) : EReal) ≤ (Erdos950.f n : EReal) := by
    intro m hm
    obtain ⟨N, hN⟩ := hlo m hm
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [EReal.coe_le_coe_iff, ← hf n]
    calc (1 - 1 / (m : ℝ)) = (((1 - 1 / (m : ℚ)) : ℚ) : ℝ) := by push_cast; ring
      _ ≤ _ := Rat.cast_le.mpr (hN n hn)
  apply le_antisymm
  · by_contra hcon
    push_neg at hcon
    obtain ⟨r, h1r, hrL⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
    have h1r' : (1 : ℝ) < r := by exact_mod_cast h1r
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (r - 1))
    have hr0 : 0 < r - 1 := by linarith
    have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := Nat.cast_pos.mp hmpos
    have hfreq : ∃ᶠ n in atTop, (Erdos950.f n : EReal) ≤ (((1 + 1 / (m : ℝ)) : ℝ) : EReal) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hle⟩ := hhi m hm1 N
      refine ⟨n, hn, ?_⟩
      rw [EReal.coe_le_coe_iff, ← hf n]
      calc _ ≤ (((1 + 1 / (m : ℚ)) : ℚ) : ℝ) := Rat.cast_le.mpr hle
        _ = (1 + 1 / (m : ℝ)) := by push_cast; ring
    have hL := Filter.liminf_le_of_frequently_le' hfreq
    have hlt : 1 + 1 / (m : ℝ) < r := by
      rw [div_lt_iff₀ hr0] at hm
      have : 1 / (m : ℝ) < r - 1 := by
        rw [div_lt_iff₀ hmpos]; nlinarith
      linarith
    have h2 : (((1 + 1 / (m : ℝ)) : ℝ) : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.mpr hlt
    exact absurd (hL.trans_lt h2) (not_lt.mpr hrL.le)
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨r, hcr, hr1⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    have hr1' : r < 1 := by exact_mod_cast hr1
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - r))
    have hr0 : 0 < 1 - r := by linarith
    have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := Nat.cast_pos.mp hmpos
    have hlt : r < 1 - 1 / (m : ℝ) := by
      rw [div_lt_iff₀ hr0] at hm
      have : 1 / (m : ℝ) < 1 - r := by
        rw [div_lt_iff₀ hmpos]; nlinarith
      linarith
    have hL : (((1 - 1 / (m : ℝ)) : ℝ) : EReal) ≤ atTop.liminf (fun n : ℕ ↦ (Erdos950.f n : EReal)) :=
      Filter.le_liminf_of_le (h := hlo' m hm1)
    exact hcr.trans ((EReal.coe_lt_coe_iff.mpr hlt).trans_le hL)
