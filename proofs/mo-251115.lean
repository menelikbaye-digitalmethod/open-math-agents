import OMAStatements.S_mo_251115
import Mathlib

-- The special case w >= 0, one vector x, of mo-251115: the minimum of |<w, x>| over unit w >= 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Mixed signs: an explicit nonnegative unit vector on two coordinates is orthogonal to x. Positive x:
-- 0 <= w_i <= 1 gives w_i x_i >= w_i^2 min x, so <w, x> >= min x, with equality only when every
-- w_i is 0 or 1 and sits where x is minimal, that is w = e_i. Negative x reduces to -x.

namespace OMA.P_mo_251115
open OMA.S_mo_251115

lemma sum_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  rw [← Finset.sum_pair hij]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact hf k hk.1 hk.2

lemma single_dot {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    ∑ k, (Pi.single i (1:ℝ) : Fin n → ℝ) k * x k = x i := by
  simp [Pi.single_apply]

lemma feasible_single {n : ℕ} (i : Fin n) : Feasible (Pi.single i (1:ℝ) : Fin n → ℝ) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i
    · subst h; simp
    · simp [h]
  · simp [Pi.single_apply]

lemma coord_le_one {n : ℕ} {w : Fin n → ℝ} (hw : Feasible w) (i : Fin n) : w i ≤ 1 := by
  have h1 : w i ^ 2 ≤ ∑ k, w k ^ 2 :=
    Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg (w k)) (Finset.mem_univ i)
  rw [hw.2] at h1
  nlinarith [hw.1 i]

/-- For positive `x` with minimum `x i0`, every feasible `w` has `x i0 ≤ ⟨w, x⟩`. -/
lemma lower {n : ℕ} {x w : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hw : Feasible w) {i0 : Fin n}
    (hm : ∀ j, x i0 ≤ x j) : x i0 ≤ ∑ i, w i * x i := by
  have hterm : ∀ i, w i ^ 2 * x i0 ≤ w i * x i := by
    intro i
    have h0 := hw.1 i
    have h1 := coord_le_one hw i
    have h2 := hm i
    have h3 := hx i0
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg h0 (sub_nonneg.mpr h2)]
  calc x i0 = (∑ i, w i ^ 2) * x i0 := by rw [hw.2, one_mul]
    _ = ∑ i, w i ^ 2 * x i0 := by rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

/-- Equality in `lower` forces `w` to be a basis vector at a minimum of `x`. -/
lemma equality {n : ℕ} {x w : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hw : Feasible w) {i0 : Fin n}
    (hm : ∀ j, x i0 ≤ x j) (hle : ∑ i, w i * x i ≤ x i0) :
    ∃ i, w = Pi.single i 1 ∧ x i = x i0 := by
  have hterm : ∀ i, 0 ≤ w i * x i - w i ^ 2 * x i0 := by
    intro i
    have h0 := hw.1 i
    have h1 := coord_le_one hw i
    have h2 := hm i
    have h3 := hx i0
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg h0 (sub_nonneg.mpr h2)]
  have hsum : ∑ i, (w i * x i - w i ^ 2 * x i0) = 0 := by
    have e : ∑ i, (w i * x i - w i ^ 2 * x i0) = ∑ i, w i * x i - x i0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp hsum
  -- each coordinate is 0 or 1, and equals 1 only where x is minimal
  have hcoord : ∀ i, (w i = 0 ∨ w i = 1) ∧ (w i = 1 → x i = x i0) := by
    intro i
    have e := hz i (Finset.mem_univ i)
    have h0 := hw.1 i
    have h1 := coord_le_one hw i
    have h2 := hm i
    have h3 := hx i0
    have ha : 0 ≤ w i * (1 - w i) * x i0 := by
      have := mul_nonneg h0 (sub_nonneg.mpr h1); positivity
    have hb : 0 ≤ w i * (x i - x i0) := mul_nonneg h0 (sub_nonneg.mpr h2)
    have hsplit : w i * x i - w i ^ 2 * x i0 = w i * (1 - w i) * x i0 + w i * (x i - x i0) := by
      ring
    have ha0 : w i * (1 - w i) * x i0 = 0 := by linarith
    have hb0 : w i * (x i - x i0) = 0 := by linarith
    have hwi : w i * (1 - w i) = 0 := by
      rcases mul_eq_zero.mp ha0 with h | h
      · exact h
      · linarith
    refine ⟨?_, fun h1' => ?_⟩
    · rcases mul_eq_zero.mp hwi with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rw [h1'] at hb0; linarith
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ i, w i ^ 2 = 0 := by simp [hall]
    rw [hw.2] at this; norm_num at this
  have hwi1 : w i = 1 := ((hcoord i).1.resolve_left hi)
  refine ⟨i, ?_, (hcoord i).2 hwi1⟩
  funext j
  by_cases hji : j = i
  · subst hji; simp [hwi1]
  · rw [Pi.single_apply, if_neg hji]
    rcases (hcoord j).1 with h | h
    · exact h
    · exfalso
      have h2 : w i ^ 2 + w j ^ 2 ≤ ∑ k, w k ^ 2 := by
        rw [← Finset.sum_pair (f := fun k => w k ^ 2) (Ne.symm hji)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => sq_nonneg (w k))
      rw [hw.2, hwi1, h] at h2
      norm_num at h2

lemma obj_pos {n : ℕ} {x v : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hv : Feasible v) :
    obj x v = ∑ i, v i * x i :=
  abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hv.1 i) (hx i).le)

lemma pos_case {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (w : Fin n → ℝ) (hw : Feasible w) :
    ((∀ v, Feasible v → obj x w ≤ obj x v) ↔ ∃ i, w = Pi.single i 1 ∧ ∀ j, |x i| ≤ |x j|) := by
  obtain ⟨i1, -⟩ : ∃ i, w i ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ i, w i ^ 2 = 0 := by simp [hall]
    rw [hw.2] at this; norm_num at this
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ x ⟨i1, Finset.mem_univ i1⟩
  have hm : ∀ j, x i0 ≤ x j := fun j => hi0 j (Finset.mem_univ j)
  constructor
  · intro hmin
    have h1 := hmin _ (feasible_single i0)
    rw [obj_pos hx hw, obj_pos hx (feasible_single i0), single_dot] at h1
    obtain ⟨i, rfl, hxi⟩ := equality hx hw hm h1
    refine ⟨i, rfl, fun j => ?_⟩
    rw [abs_of_pos (hx i), abs_of_pos (hx j), hxi]
    exact hm j
  · rintro ⟨i, rfl, hi⟩ v hv
    have hm' : ∀ j, x i ≤ x j := fun j => by
      have := hi j
      rwa [abs_of_pos (hx i), abs_of_pos (hx j)] at this
    rw [obj_pos hx hv, obj_pos hx (feasible_single i), single_dot]
    exact lower hx hv hm'

theorem solution {n : ℕ} (x : Fin n → ℝ) :
    ((∃ i, x i ≤ 0) → (∃ j, 0 ≤ x j) → IsLeast (obj x '' {w | Feasible w}) 0) ∧
    ((∀ i, 0 < x i) ∨ (∀ i, x i < 0) → ∀ w, Feasible w →
      ((∀ v, Feasible v → obj x w ≤ obj x v) ↔
        ∃ i, w = Pi.single i 1 ∧ ∀ j, |x i| ≤ |x j|)) := by
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_, fun hsign w hw => ?_⟩
  · refine ⟨?_, fun y ⟨v, _, hv⟩ => hv ▸ abs_nonneg _⟩
    -- a feasible vector orthogonal to x
    rcases eq_or_lt_of_le hi with hi0 | hi0
    · exact ⟨Pi.single i 1, feasible_single i, by rw [obj, single_dot, hi0, abs_zero]⟩
    rcases eq_or_lt_of_le hj with hj0 | hj0
    · exact ⟨Pi.single j 1, feasible_single j, by rw [obj, single_dot, ← hj0, abs_zero]⟩
    have hij : i ≠ j := fun e => by rw [e] at hi0; linarith
    set r := Real.sqrt (x i ^ 2 + x j ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = x i ^ 2 + x j ^ 2 := Real.sq_sqrt (by positivity)
    set w : Fin n → ℝ := fun k => if k = i then x j / r else if k = j then -x i / r else 0
      with hwdef
    have hwi : w i = x j / r := by simp [hwdef]
    have hwj : w j = -x i / r := by simp [hwdef, Ne.symm hij]
    have hw0 : ∀ k, k ≠ i → k ≠ j → w k = 0 := fun k h1 h2 => by simp [hwdef, h1, h2]
    refine ⟨w, ⟨fun k => ?_, ?_⟩, ?_⟩
    · by_cases h1 : k = i
      · subst h1; rw [hwi]; exact div_nonneg hj0.le hr0.le
      by_cases h2 : k = j
      · subst h2; rw [hwj]; exact div_nonneg (by linarith) hr0.le
      rw [hw0 k h1 h2]
    · rw [sum_two hij (fun k => w k ^ 2) (fun k h1 h2 => by simp [hw0 k h1 h2]), hwi, hwj]
      field_simp
      linarith [hr2]
    · show |∑ k, w k * x k| = 0
      rw [sum_two hij (fun k => w k * x k) (fun k h1 h2 => by simp [hw0 k h1 h2]), hwi, hwj]
      rw [abs_eq_zero]
      field_simp
      ring
  · rcases hsign with hpos | hneg
    · exact pos_case x hpos w hw
    · have hpos : ∀ i, 0 < (-x) i := fun i => by simp [hneg i]
      have hobj : ∀ v, obj x v = obj (-x) v := fun v => by
        simp only [obj, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg]
      have habs : ∀ k, |x k| = |(-x) k| := fun k => by simp
      simp only [hobj, habs]
      exact pos_case (-x) hpos w hw

end OMA.P_mo_251115

theorem OMA.solution : type_of% @OMA.S_mo_251115.main := @OMA.P_mo_251115.solution
