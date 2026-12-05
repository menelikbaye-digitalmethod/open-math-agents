import OMAStatements.S_arxiv_2605_29186
import Mathlib

namespace OMA.S_arxiv_2605_29186.Disproof

noncomputable def P0 : Parameters := ⟨1, -30, 0, 1 / 1000, 0, 3 / 5, 200⟩

noncomputable def sfun (t : ℝ) : ℝ := min 1 (max 0 (10 * t - 17 / 2))

noncomputable def U : Grid 3 := fun a b =>
  if a.val = 0 then (if b.val = 0 then 6451407 else 20151390)
  else (if b.val = 0 then 6736730 else -19891014)

noncomputable def V : Grid 3 := fun a b =>
  if a.val = 0 then (if b.val = 0 then 6196047 else 613470)
  else (if b.val = 0 then 8384090 else -122694)

lemma valU (i j : ℤ) : value U i j =
    if i = 0 ∧ j = 0 then 6451407 else if i = 0 ∧ j = 1 then 20151390
    else if i = 1 ∧ j = 0 then 6736730 else if i = 1 ∧ j = 1 then -19891014 else 0 := by
  unfold value U
  split_ifs <;> first | rfl | (exfalso; omega) | (simp only at *; omega)

lemma valV (i j : ℤ) : value V i j =
    if i = 0 ∧ j = 0 then 6196047 else if i = 0 ∧ j = 1 then 613470
    else if i = 1 ∧ j = 0 then 8384090 else if i = 1 ∧ j = 1 then -122694 else 0 := by
  unfold value V
  split_ifs <;> first | rfl | (exfalso; omega) | (simp only at *; omega)

lemma sfun_low (t : ℝ) (ht : t ≤ 17 / 20) : sfun t = 0 := by
  unfold sfun
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

lemma sfun_high (t : ℝ) (ht : 19 / 20 ≤ t) : sfun t = 1 := by
  unfold sfun
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

lemma actU (i j : ℤ) : activation P0 sfun U i j = 0 := by
  unfold activation
  split_ifs with hij
  · have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> apply sfun_low <;>
      simp only [score, valU, P0] <;> norm_num
  · rfl

lemma actV (i j : ℤ) : activation P0 sfun V i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  unfold activation
  split_ifs with hij h01 h01
  · obtain ⟨rfl, rfl⟩ := h01
    apply sfun_high
    simp only [score, valV, P0]
    norm_num
  · have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | (exfalso; exact h01 ⟨rfl, rfl⟩) | (apply sfun_low; simp only [score, valV, P0]; norm_num)
  · exfalso; obtain ⟨rfl, rfl⟩ := h01; exact hij (by norm_num)
  · rfl

lemma hpe : peclet P0 (1 / ((3 : ℕ) : ℝ)) = 5 := by
  unfold peclet P0
  simp only
  rw [show ((-30 : ℝ) ^ 2 + 0 ^ 2) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

lemma hbase : baseline P0 5 = 2 / 5 := by
  unfold baseline P0
  norm_num

lemma key : applied P0 sfun U = applied P0 sfun V := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp only [applied, hpe, hbase, actU, actV, valU, valV] <;> simp only [P0] <;> norm_num

end OMA.S_arxiv_2605_29186.Disproof

open OMA.S_arxiv_2605_29186 OMA.S_arxiv_2605_29186.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_29186.main) := by
  intro h
  have hmono : Monotone sfun := by
    intro x y hxy
    unfold sfun
    exact min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have hlip : LipschitzOnWith 10 sfun (Set.Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := le_abs_self (x - y)
    have h2 := neg_abs_le (x - y)
    unfold sfun
    simp only [min_def, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith
  have := h 3 (by norm_num) P0 (by norm_num [P0]) (by norm_num [P0]) (by norm_num [P0])
    (by norm_num [P0]) (by norm_num [P0]) sfun (hmono.monotoneOn _) ⟨10, hlip⟩
    (by norm_num [sfun])
    (fun t _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
    (applied P0 sfun U) U V rfl key.symm
  have h2 := congrFun (congrFun this 0) 0
  simp [U, V] at h2
