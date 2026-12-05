import OMAStatements.S_mo_335264
import Mathlib

open OMA.S_mo_335264

theorem OMA.solution : type_of% @OMA.S_mo_335264.main := by
  intro h t x y lo hi _ _ _ hx hy _ _ _ hhi hmin_lo _ hmin_sum piece hpiece _
  have hlo_ge : 3 ≤ lo.length := by
    match lo with
    | [] => simp [cut, minima] at hmin_lo
    | [a] =>
      simp only [cut, List.singleton_append, minima, add_zero] at hmin_lo
      split_ifs at hmin_lo <;> omega
    | [a, b] =>
      simp only [cut, List.cons_append, List.nil_append, minima, add_zero] at hmin_lo
      split_ifs at hmin_lo with h1 h2 h2 <;> try omega
      linarith
    | _ :: _ :: _ :: _ => simp
  have hmin_hi : 1 ≤ minima h (cut y x hi) := by omega
  have hhi_ge : 3 ≤ hi.length := by
    match hi with
    | [] => simp [cut, minima] at hmin_hi
    | [a] =>
      have ha : t < h a := hhi a (by simp)
      simp only [cut, List.singleton_append, minima, add_zero] at hmin_hi
      split_ifs at hmin_hi with h1
      · linarith
      · omega
    | [a, b] =>
      have ha : t < h a := hhi a (by simp)
      have hb : t < h b := hhi b (by simp)
      simp only [cut, List.cons_append, List.nil_append, minima, add_zero] at hmin_hi
      split_ifs at hmin_hi with h1 h2 h2
      · linarith
      · linarith
      · linarith
      · omega
    | _ :: _ :: _ :: _ => simp
  rcases hpiece with rfl | rfl
  · simp [cut]; omega
  · simp [cut]; omega
