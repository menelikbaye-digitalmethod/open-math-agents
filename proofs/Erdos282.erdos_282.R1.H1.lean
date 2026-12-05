import OMAReductions.R_Erdos282_erdos_282_R1

-- The absorption lemma follows LD’s merged proof of this step.

open Filter Real

namespace LD282

theorem absorb : ∀ (t : ℕ) (A : Set ℕ) (x : ℚ),
    Erdos282.greedyUnitFractionRem A x t = 0 →
      Erdos282.greedyUnitFractionRem A x (t + 1) = 0 := by
  intro t
  induction t with
  | zero =>
    intro A x h
    rw [Erdos282.greedyUnitFractionRem] at h ⊢
    split_ifs at h ⊢ with hx
    · rfl
    · simp only at h ⊢
      rw [Erdos282.greedyUnitFractionRem, if_pos (le_of_eq h)]
  | succ s ih =>
    intro A x h
    rw [Erdos282.greedyUnitFractionRem] at h ⊢
    split_ifs at h ⊢ with hx
    · rfl
    · exact ih _ _ h

end LD282

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1.H1 := by
  intro hyp x hx hodd
  have pos := Rat.num_pos.mpr hx.1
  have repr : (x.num.natAbs:ℚ) / x.den = x := by
    rw [Nat.cast_natAbs, abs_of_pos pos, Rat.num_div_den]
  have small : x.num.natAbs < x.den := by
    have v := (div_lt_one (Nat.cast_pos.mpr x.den_pos : (0:ℚ)<x.den)).mp (repr.trans_lt hx.2)
    exact_mod_cast v
  obtain ⟨t, ht⟩ := hyp _ _ (Int.natAbs_pos.mpr pos.ne') small hodd x.reduced
  rw [repr] at ht
  apply eventually_atTop.mpr
  refine ⟨t, fun s hs => ?_⟩
  induction s, hs using Nat.le_induction with
  | base => exact ht
  | succ s _ ih => exact LD282.absorb s _ x ih
