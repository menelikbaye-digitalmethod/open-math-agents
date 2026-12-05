import OMAStatements.S_mo_192308
import Mathlib

open OMA.S_mo_192308

theorem OMA.solution : type_of% @OMA.S_mo_192308.main := by
  intro p _ hp2 s
  have hk : (p - 1) / 2 = p / 2 := by
    have := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2; omega
  have hpos : p / 2 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  constructor
  · rw [Finset.card_eq_one]
    exact ⟨s, by ext x; simp [hk, hpos, sub_eq_zero]⟩
  · have : Finset.univ.image (fun x : ZMod p => (x - s) ^ ((p - 1) / 2)) = {0, 1, -1} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hk]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x - s = 0
        · simp [hx, hpos]
        · exact .inr (ZMod.pow_div_two_eq_neg_one_or_one p hx)
      · rintro (rfl | rfl | rfl)
        · exact ⟨s, by simp [hpos]⟩
        · exact ⟨s + 1, by simp⟩
        · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
          have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
          refine ⟨s + a, ?_⟩
          rw [add_sub_cancel_left]
          exact (ZMod.pow_div_two_eq_neg_one_or_one p ha0).resolve_left
            fun h => ha ((ZMod.euler_criterion p ha0).2 h)
    rw [this, Finset.card_insert_of_notMem, Finset.card_pair
      (Ring.neg_one_ne_one_of_char_ne_two hchar).symm]
    simp
