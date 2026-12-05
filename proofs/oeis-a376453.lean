import OMAStatements.S_oeis_a376453
import Mathlib

/-! Disproof of the A376453 gap conjecture: 104080799 and 104080805 are consecutive terms. -/

namespace OMA.P_oeis_a376453

open OMA.S_oeis_a376453

theorem qs_mono {k l : ℕ} (h : k ≤ l) : qs k ≤ qs l :=
  Nat.div_le_div_right (Nat.pow_le_pow_left h 2)

theorem topIndex_eq {r k : ℕ} (hk : k ≤ r + 2) (h1 : qs k ≤ r) (h2 : r < qs (k + 1)) :
    topIndex r = k := by
  unfold topIndex
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ => h1, fun n hn _ hP => ?_⟩
  have := qs_mono (show k + 1 ≤ n by omega)
  exact absurd hP (by omega)

theorem parts_zero (f : ℕ) : parts f 0 = [] := by
  cases f <;> rfl

theorem parts_step (f r k r' : ℕ) (hf : r ≤ f) (hr : 0 < r) (hk : k ≤ r + 2)
    (h1 : k ^ 2 / 4 ≤ r) (h2 : r < (k + 1) ^ 2 / 4) (hr' : r - k ^ 2 / 4 = r') :
    parts f r = k ^ 2 / 4 :: parts (f - 1) r' := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have ht : topIndex r = k := topIndex_eq hk h1 h2
  simp only [parts, ht, qs, Nat.add_sub_cancel]
  rw [if_neg (by omega), hr']

theorem T1 : T 104080799 := by
  unfold T rep
  rw [parts_step _ _ 20403 10197 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 201 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 19 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), parts_zero]
  rfl

theorem T2 : T 104080805 := by
  unfold T rep
  rw [parts_step _ _ 20404 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), parts_zero]
  rfl

theorem N0 : ¬ T 104080800 := by
  unfold T rep
  rw [parts_step _ _ 20403 10198 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 201 98 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), parts_zero]
  decide

theorem N1 : ¬ T 104080801 := by
  unfold T rep
  rw [parts_step _ _ 20403 10199 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 201 99 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 19 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), parts_zero]
  decide

theorem N2 : ¬ T 104080802 := by
  unfold T rep
  rw [parts_step _ _ 20403 10200 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 201 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 20 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), parts_zero]
  decide

theorem N3 : ¬ T 104080803 := by
  unfold T rep
  rw [parts_step _ _ 20403 10201 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [parts_step _ _ 202 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), parts_zero]
  decide

theorem N4 : ¬ T 104080804 := by
  unfold T rep
  rw [parts_step _ _ 20404 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), parts_zero]
  decide

theorem count_gap {p : ℕ → Prop} [DecidablePred p] (a : ℕ) (h0 : p a) (h1 : ¬ p (a + 1))
    (h2 : ¬ p (a + 2)) (h3 : ¬ p (a + 3)) (h4 : ¬ p (a + 4)) (h5 : ¬ p (a + 5)) :
    Nat.count p (a + 6) = Nat.count p a + 1 := by
  simp only [Nat.count_succ, if_pos h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

open Classical in
theorem count_eq : Nat.count T (104080799 + 6) = Nat.count T 104080799 + 1 :=
  count_gap 104080799 T1 N0 N1 N2 N3 N4

end OMA.P_oeis_a376453

open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376453.main) := by
  intro h
  have h6 : (6 : ℕ) ∈ {d : ℕ | ∃ n ≥ 1, OMA.S_oeis_a376453.a (n + 1) - OMA.S_oeis_a376453.a n = d} := by
    refine ⟨Nat.count OMA.S_oeis_a376453.T 104080799 + 1, by omega, ?_⟩
    simp only [OMA.S_oeis_a376453.a, Nat.add_sub_cancel]
    rw [← OMA.P_oeis_a376453.count_eq, Nat.nth_count (show OMA.S_oeis_a376453.T (104080799 + 6) from OMA.P_oeis_a376453.T2),
      Nat.nth_count OMA.P_oeis_a376453.T1]
  rw [h] at h6
  simp at h6
