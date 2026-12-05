import OMAStatements.S_oeis_a280520
import Mathlib

open OMA.S_oeis_a280520

lemma H3 : H 3 = 11 / 6 := by
  simp [H, Finset.sum_range_succ]; norm_num

lemma H4 : H 4 = 25 / 12 := by
  simp [H, Finset.sum_range_succ]; norm_num

lemma A3 : A055980 3 = 1 := by
  rw [A055980, H3, Int.floor_eq_iff]; norm_num

lemma A4 : A055980 4 = 2 := by
  rw [A055980, H4, Int.floor_eq_iff]; norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280520.main) := by
  intro hm
  have hx : StrictMono (![2, 3, 6] : Fin 3 → ℕ) := by
    rw [Fin.strictMono_iff_lt_succ]; decide
  have k := hm 3 (by rw [A3, A4]; norm_num) ![2, 3, 6] hx (by decide)
    (by rw [A3, Fin.sum_univ_three]; simp [Matrix.cons_val]; norm_num) (by norm_num)
  simp at k
