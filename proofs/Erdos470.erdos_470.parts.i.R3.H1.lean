import OMAReductions.R_Erdos470_erdos_470_parts_i_R3

-- Step Erdos470.erdos_470.parts.i.R3.H1: hypothesis H1 of reduction Erdos470.erdos_470.parts.i.R3
-- Credit: @Stackcalw
-- Reduction by @fd44fdg (PR 55609).

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R3.H1 := by
  intro d n hn hdn hd
  obtain ⟨k, rfl⟩ := hdn
  obtain ⟨_, s, hs, hsum⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨hn, s.image (fun i => i * k), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Nat.mem_properDivisors.mp (hs hi)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hi'.1 k, Nat.mul_lt_mul_of_lt_of_le hi'.2 le_rfl hk⟩
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hk h), ← Finset.sum_mul, hsum]
-- (check re-run after the reduction merged)
