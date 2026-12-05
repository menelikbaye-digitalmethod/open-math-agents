import OMAStatements.S_arxiv_2204_11283
import Mathlib

open OMA.S_arxiv_2204_11283 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_11283.main := by
  intro V _ G hG hc
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hc
  have hp (v : V) : 0 < totalDistance G v := by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    exact lt_of_lt_of_le (Nat.cast_pos.2 (hG.pos_dist_of_ne hw.symm))
      (single_le_sum (fun _ _ => Nat.cast_nonneg _) (mem_univ w))
  have hS : 0 < ∑ v : V, totalDistance G v := sum_pos (fun v _ => hp v) univ_nonempty
  unfold closeness meanDistance vertexCloseness
  rw [show ∑ u : V, ∑ v : V, (G.dist u v : ℝ) = ∑ v : V, totalDistance G v from rfl,
    show ∑ v : V, ((Fintype.card V : ℝ) - 1) / totalDistance G v = ((Fintype.card V : ℝ) - 1) * ∑ v : V, 1 ^ 2 / totalDistance G v by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  have hcs := sq_sum_div_le_sum_sq_div (univ : Finset V) (fun _ => (1 : ℝ)) (fun v _ => hp v)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hn1 : (0 : ℝ) < Fintype.card V - 1 := by linarith
  rw [div_le_iff₀ hS] at hcs
  calc (1 : ℝ) = (Fintype.card V : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 := (div_self (by positivity)).symm
    _ ≤ (∑ x, 1 ^ 2 / totalDistance G x) * (∑ v, totalDistance G v) / (Fintype.card V : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hcs (by positivity)
    _ = _ := by field_simp [hn0.ne', hn1.ne']
