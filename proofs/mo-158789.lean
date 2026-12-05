import OMAStatements.S_mo_158789
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158789.main := by
  intro S Y _ _ _ _ p t l o hp hps ht hts hl hls j e he q w post risk
  have hw (x : S) : w x = ∑ s, j s x o := by
    dsimp [w, q, j]
    rw [Finset.sum_mul]
  have hz : ∑ x, w x = e := by
    simp only [hw]
    exact Finset.sum_comm
  have hn : ∑ x, post x = 1 := by
    change ∑ x, w x / (∑ z, w z) = 1
    rw [← Finset.sum_div, hz, div_self (ne_of_gt he)]
  have hr (a : S) : risk a = 1 - post a := by
    have hnum : (∑ s, ∑ x, j s x o * (if x = a then 0 else 1)) =
        (∑ x, w x) - w a := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ← hw]
      have hsplit (x : S) : w x * (if x = a then 0 else 1) =
          w x - (if x = a then w a else 0) := by
        by_cases h : x = a <;> simp [h]
      simp [hsplit, Finset.sum_sub_distrib]
    change _ / e = 1 - w a / (∑ z, w z)
    rw [hnum, hz, sub_div, div_self (ne_of_gt he)]
  refine ⟨?_, hn, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ w x / (∑ z, w z)
    rw [hz, hw]
    exact div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (mul_nonneg (hp s) (ht s x)) (hl x o)) he.le
  · intro x
    change w x / (∑ z, w z) = _
    rw [hz, hw]
  · obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  · intro a
    constructor
    · constructor <;> intro h b
      · change w b / (∑ z, w z) ≤ w a / (∑ z, w z)
        rw [hz]
        exact (div_le_div_iff_of_pos_right he).2 (h b)
      · have hb := h b
        change w b / (∑ z, w z) ≤ w a / (∑ z, w z) at hb
        rw [hz] at hb
        exact (div_le_div_iff_of_pos_right he).1 hb
    · constructor <;> intro h b
      · rw [hr a, hr b]
        linarith [h b]
      · have hb := h b
        rw [hr a, hr b] at hb
        linarith
