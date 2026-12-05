import OMAReductions.R_mse_1416221_R1

-- Original prime-direction proof: @luciusacarr; reduction and related proof #33350: @marcusbuffett.
-- Mersenne monotonicity and its successor identity remove the explicit arithmetic bounds.

open OMA.S_mse_1416221 in
theorem OMA.solution : OMA.R_mse_1416221_R1.H1 := by
  intro q hq hq2 hM
  let : Fact (mersenne q).Prime := ⟨hM⟩
  have hm : 3 < mersenne q := (mersenne_lt_mersenne (p := 2)).2 hq2
  have h3 : (3 : ZMod (mersenne q)) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 3 (mersenne q)).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hm)
  have key (i) : S q i = (3 : ZMod (mersenne q)) ^ (2 ^ (i + 1)) +
      ((3 : ZMod (mersenne q)) ^ (2 ^ (i + 1)))⁻¹ := by
    induction i with
    | zero => simp only [S]; norm_num
    | succ i ih =>
      rw [S, ih, pow_succ (2 : ℕ) (i + 1), pow_mul]
      field_simp [h3]
      ring
  have hf : (3 : ZMod (mersenne q)) ^ (2 ^ q) = 9 := by
    rw [← succ_mersenne q, pow_succ, ZMod.pow_card]
    norm_num
  rw [key, Nat.sub_add_cancel hq.one_le, hf]
  rfl
