import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1
import Mathlib

-- Step Erdos1072.erdos_1072.parts.i.R1.H1: hypothesis H1 of reduction Erdos1072.erdos_1072.parts.i.R1
-- Credit: @ehsanmok

open Nat

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R1.H1 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hNp, hp, hn⟩ := h (B + 3)
  have hW : p ∣ (p - 1)! + 1 := by
    have h1 : (((p - 1)! : ℕ) : ZMod p) = -1 := (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).1 hp
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h1]; ring
  have hf : Erdos1072.f p = p - 1 := by
    unfold Erdos1072.f
    apply le_antisymm
    · apply Nat.sInf_le
      exact (Nat.modEq_zero_iff_dvd).2 hW
    · apply le_csInf ⟨p - 1, (Nat.modEq_zero_iff_dvd).2 hW⟩
      intro n hnS
      have hd : p ∣ n ! + 1 := (Nat.modEq_zero_iff_dvd).1 hnS
      by_contra hlt
      push Not at hlt
      by_cases h2 : 2 ≤ n
      · exact hn n h2 (by omega) hd
      · have : n ! = 1 := by
          interval_cases n <;> rfl
        rw [this] at hd
        have := Nat.le_of_dvd (by norm_num) hd
        omega
  have := hB ⟨hp, hf⟩
  omega
