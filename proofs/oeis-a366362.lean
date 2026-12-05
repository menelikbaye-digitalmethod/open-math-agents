import OMAStatements.S_oeis_a366362

-- gcd = n iff n divides -f; move to ZMod n, then shift both index ranges 1..n to 0..n-1 (summand periodic in n).
open OMA.S_oeis_a366362 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a366362.main := by
  intro n hn
  have s : ∀ h : ℕ → ℕ, h n = h 0 → ∑ x ∈ Icc 1 n, h x = ∑ x ∈ range n, h x := fun h e => by
    rw [← sum_Ico_add_eq_sum_Icc hn, sum_range_eq_add_Ico _ hn, e, add_comm]
  rw [T, a060457, sum_comm]
  simp [f, show ∀ a : ℤ, Int.gcd a n = n ↔ ↑n ∣ -a by simp [← Int.gcd_eq_natAbs_right_iff_dvd], ← ZMod.intCast_zmod_eq_zero_iff_dvd, s]
  ring_nf
