import OMAStatements.S_arxiv_2208_05630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  unfold OMA.S_arxiv_2208_05630.SymmetricSubcycle
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun step _ => ?_
  have h1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples ((step.val + 1 : ℕ) : ZMod n))
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by omega), Nat.card_zmod] at h1
  change (AddSubgroup.zmultiples ((step.val + 1 : ℕ) : ZMod n)).index = _
  have hg : 0 < Nat.gcd n (step.val + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : Nat.gcd n (step.val + 1) ∣ n := Nat.gcd_dvd_left _ _
  have hpos : 0 < n / Nat.gcd n (step.val + 1) := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hg
  rw [Nat.gcd_comm]
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, Nat.div_mul_cancel hd]
