import OMAReductions.R_Erdos643_erdos_643_parts_ii_R3_H2_R1
import Mathlib

-- Step Erdos643.erdos_643.parts.ii.R3.H2.R1.H1: the total charge of a family is at most 2 C(n, 2)
-- Credit: @Salofe
-- Double counting. Pair part: a pair p lying in d(p) members hands 1 / d(p) to each of them, so
-- at most 1 in total, and there are C(n, 2) pairs. Wing part: an ordered pair (x, y) hands
-- 1 / (2 w(x, y)) to each of its w(x, y) wings at x, so at most 1 / 2 in total, and nothing when
-- x = y; there are n (n - 1) ordered pairs of distinct points.

namespace OMA.Helpers

open Finset

/-- A natural number times its reciprocal is at most one. -/
lemma chg643_mul_inv_le_one (d : ℕ) : (d : ℚ) * ((1 : ℚ) / (d : ℚ)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    simp
  · have hd : (d : ℚ) ≠ 0 := by positivity
    rw [mul_one_div_cancel hd]

/-- A natural number times the reciprocal of its double is at most one half. -/
lemma chg643_mul_half_inv_le (d : ℕ) : (d : ℚ) * ((1 : ℚ) / (2 * (d : ℚ))) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    simp
  · have hd : (d : ℚ) ≠ 0 := by positivity
    have h2 : (d : ℚ) * ((1 : ℚ) / (2 * (d : ℚ))) = 1 / 2 := by
      field_simp
    rw [h2]

/-- The pair part of the total charge is at most the number of pairs. -/
lemma chg643_pair_part (n : ℕ) (H : Finset (Finset (Fin n))) :
    ∑ E ∈ H, ∑ p ∈ E.powersetCard 2, (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)
      ≤ (n.choose 2 : ℚ) := by
  have hswap : ∑ E ∈ H, ∑ p ∈ E.powersetCard 2,
        (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)
      = ∑ p ∈ (univ : Finset (Fin n)).powersetCard 2, ∑ _E ∈ H.filter (fun e => p ⊆ e),
          (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ) := by
    apply Finset.sum_comm'
    intro E p
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  rw [hswap]
  calc ∑ p ∈ (univ : Finset (Fin n)).powersetCard 2, ∑ _E ∈ H.filter (fun e => p ⊆ e),
          (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)
      ≤ ∑ _p ∈ (univ : Finset (Fin n)).powersetCard 2, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro p _
        rw [Finset.sum_const, nsmul_eq_mul]
        exact chg643_mul_inv_le_one _
    _ = (n.choose 2 : ℚ) := by
        rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin]
        simp

/-- One ordered pair `(x, y)` hands out at most one half, and nothing when `x = y`. -/
lemma chg643_wing_term (n : ℕ) (H : Finset (Finset (Fin n))) (x y : Fin n) :
    ∑ E ∈ H, (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0)
      ≤ (1 : ℚ) / 2 - (if x = y then (1 : ℚ) / 2 else 0) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    have hempty : H.filter (fun e => x ∈ e ∧ x ∉ e ∧ insert x (e.erase x) ∈ H) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro e _ h
      exact h.2.1 h.1
    rw [hempty]
    simp
  · rw [if_neg hxy, sub_zero]
    exact chg643_mul_half_inv_le _

/-- The wing part of the total charge is at most the number of pairs. -/
lemma chg643_wing_part (n : ℕ) (H : Finset (Finset (Fin n))) :
    ∑ E ∈ H, ∑ x : Fin n, ∑ y : Fin n,
        (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0)
      ≤ (n.choose 2 : ℚ) := by
  have hswap : ∑ E ∈ H, ∑ x : Fin n, ∑ y : Fin n,
        (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0)
      = ∑ x : Fin n, ∑ y : Fin n, ∑ E ∈ H,
        (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
  rw [hswap]
  calc ∑ x : Fin n, ∑ y : Fin n, ∑ E ∈ H,
        (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0)
      ≤ ∑ x : Fin n, ∑ y : Fin n, ((1 : ℚ) / 2 - (if x = y then (1 : ℚ) / 2 else 0)) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => chg643_wing_term n H x y))
    _ = (n.choose 2 : ℚ) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
        rw [Nat.cast_choose_two]
        ring

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos643_erdos_643_parts_ii_R3_H2_R1.H1
  intro n H
  rw [Finset.sum_add_distrib]
  have ha := OMA.Helpers.chg643_pair_part n H
  have hb := OMA.Helpers.chg643_wing_part n H
  linarith
