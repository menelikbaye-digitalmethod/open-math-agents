import OMAStatements.S_oeis_a323274
import Mathlib

namespace OMA.A323274proof

open OMA.S_oeis_a323274

lemma s4 : ∑ k ∈ Finset.range (4 + 1), 1 / (k.factorial : ℝ) = 65 / 24 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma s5 : ∑ k ∈ Finset.range (5 + 1), 1 / (k.factorial : ℝ) = 163 / 60 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- As written, b(4) = a(4)/a(5) is at most 1, far below n + 1 = 5. -/
theorem a323274_false : ¬ (type_of% @OMA.S_oeis_a323274.main) := by
  intro h
  have h4 := (h 4 (by norm_num)).1.1
  have he := Real.exp_one_gt_d9
  have hT5 : 0 < Real.exp 1 - 163 / 60 := by linarith
  have hT : Real.exp 1 - 163 / 60 ≤ Real.exp 1 - 65 / 24 := by linarith
  have ha : (a 4 : ℝ) ≤ a 5 := by
    unfold a
    rw [s4, s5]
    exact_mod_cast Int.ceil_mono (one_div_le_one_div_of_le hT5 hT)
  have hpos : (0 : ℝ) < a 5 := by
    unfold a
    rw [s5]
    exact_mod_cast Int.ceil_pos.mpr (by positivity)
  have hb : b 4 ≤ 1 := by
    unfold b
    exact (div_le_one hpos).mpr ha
  norm_num at h4
  linarith

end OMA.A323274proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a323274.main) := OMA.A323274proof.a323274_false
