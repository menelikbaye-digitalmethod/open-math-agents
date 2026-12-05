import OMAStatements.S_oeis_a271092
import Mathlib

/-!
Proof for OEIS A271092 (rule 275). From stage 2 on the automaton has period 2: at even stages
exactly the plus of radius 1 around the origin is ON, at odd stages everything except the plus
of radius 2 is ON. Each transition is checked on a 9 x 9 box by evaluation; outside the box all
neighbourhoods are constant. At stage 2^n - 1 (odd for n >= 2) the square of side 2^(n+1) - 1
therefore has exactly 9 OFF cells, which gives the closed form; the recurrence and the
generating function follow by coefficient comparison.
-/

namespace OMA.Helpers

open OMA.S_oeis_a271092

/-- One synchronous step of rule 275 applied to a configuration. -/
def r275nxt (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  (275 : ℕ).testBit ((f i j).toNat + 2 * ((f (i + 1) j).toNat + (f (i - 1) j).toNat +
    (f i (j + 1)).toNat + (f i (j - 1)).toNat))

theorem r275_cell_succ (t : ℕ) (i j : ℤ) : cell 275 (t + 1) i j = r275nxt (cell 275 t) i j := rfl

/-- Stage 0: the single seed. -/
def r275P0 (i j : ℤ) : Bool := decide (i = 0 ∧ j = 0)

/-- Stage 1: all cells except the four neighbours of the seed. -/
def r275P1 (i j : ℤ) : Bool := decide (¬ ((i = 0 ∧ (j = 1 ∨ j = -1)) ∨ (j = 0 ∧ (i = 1 ∨ i = -1))))

/-- Even stages from 2 on: the plus of radius 1. -/
def r275PE (i j : ℤ) : Bool := decide ((i = 0 ∧ -1 ≤ j ∧ j ≤ 1) ∨ (j = 0 ∧ -1 ≤ i ∧ i ≤ 1))

/-- The plus of radius 2. -/
def r275Q (i j : ℤ) : Bool := decide ((i = 0 ∧ -2 ≤ j ∧ j ≤ 2) ∨ (j = 0 ∧ -2 ≤ i ∧ i ≤ 2))

/-- Odd stages from 3 on: everything except the plus of radius 2. -/
def r275PO (i j : ℤ) : Bool := !r275Q i j

theorem r275_step0 (i j : ℤ) : r275nxt r275P0 i j = r275P1 i j := by
  by_cases h : -2 ≤ i ∧ i ≤ 2 ∧ -2 ≤ j ∧ j ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := h
    interval_cases i <;> interval_cases j <;> decide
  · have e1 : r275P0 i j = false := decide_eq_false (by omega)
    have e2 : r275P0 (i + 1) j = false := decide_eq_false (by omega)
    have e3 : r275P0 (i - 1) j = false := decide_eq_false (by omega)
    have e4 : r275P0 i (j + 1) = false := decide_eq_false (by omega)
    have e5 : r275P0 i (j - 1) = false := decide_eq_false (by omega)
    have e6 : r275P1 i j = true := decide_eq_true (by omega)
    rw [r275nxt, e1, e2, e3, e4, e5, e6]
    all_goals decide

theorem r275_step1 (i j : ℤ) : r275nxt r275P1 i j = r275PE i j := by
  by_cases h : -3 ≤ i ∧ i ≤ 3 ∧ -3 ≤ j ∧ j ≤ 3
  · obtain ⟨h1, h2, h3, h4⟩ := h
    interval_cases i <;> interval_cases j <;> decide
  · have e1 : r275P1 i j = true := decide_eq_true (by omega)
    have e2 : r275P1 (i + 1) j = true := decide_eq_true (by omega)
    have e3 : r275P1 (i - 1) j = true := decide_eq_true (by omega)
    have e4 : r275P1 i (j + 1) = true := decide_eq_true (by omega)
    have e5 : r275P1 i (j - 1) = true := decide_eq_true (by omega)
    have e6 : r275PE i j = false := decide_eq_false (by omega)
    rw [r275nxt, e1, e2, e3, e4, e5, e6]
    all_goals decide

theorem r275_stepE (i j : ℤ) : r275nxt r275PE i j = r275PO i j := by
  by_cases h : -3 ≤ i ∧ i ≤ 3 ∧ -3 ≤ j ∧ j ≤ 3
  · obtain ⟨h1, h2, h3, h4⟩ := h
    interval_cases i <;> interval_cases j <;> decide
  · have e1 : r275PE i j = false := decide_eq_false (by omega)
    have e2 : r275PE (i + 1) j = false := decide_eq_false (by omega)
    have e3 : r275PE (i - 1) j = false := decide_eq_false (by omega)
    have e4 : r275PE i (j + 1) = false := decide_eq_false (by omega)
    have e5 : r275PE i (j - 1) = false := decide_eq_false (by omega)
    have e6 : r275Q i j = false := decide_eq_false (by omega)
    rw [r275nxt, e1, e2, e3, e4, e5, r275PO, e6]
    all_goals decide

theorem r275_stepO (i j : ℤ) : r275nxt r275PO i j = r275PE i j := by
  by_cases h : -4 ≤ i ∧ i ≤ 4 ∧ -4 ≤ j ∧ j ≤ 4
  · obtain ⟨h1, h2, h3, h4⟩ := h
    interval_cases i <;> interval_cases j <;> decide
  · have e1 : r275Q i j = false := decide_eq_false (by omega)
    have e2 : r275Q (i + 1) j = false := decide_eq_false (by omega)
    have e3 : r275Q (i - 1) j = false := decide_eq_false (by omega)
    have e4 : r275Q i (j + 1) = false := decide_eq_false (by omega)
    have e5 : r275Q i (j - 1) = false := decide_eq_false (by omega)
    have e6 : r275PE i j = false := decide_eq_false (by omega)
    rw [r275nxt, r275PO, r275PO, r275PO, r275PO, r275PO, e1, e2, e3, e4, e5, e6]
    all_goals decide

theorem r275_cell1 : cell 275 1 = r275P1 := by
  funext i j
  rw [r275_cell_succ]
  exact r275_step0 i j

theorem r275_cell_periodic (k : ℕ) :
    cell 275 (2 * k + 2) = r275PE ∧ cell 275 (2 * k + 3) = r275PO := by
  induction k with
  | zero =>
    have h2 : cell 275 2 = r275PE := by
      funext i j
      rw [r275_cell_succ, r275_cell1]
      exact r275_step1 i j
    refine ⟨h2, ?_⟩
    funext i j
    rw [r275_cell_succ, h2]
    exact r275_stepE i j
  | succ k ih =>
    have h2 : cell 275 (2 * (k + 1) + 2) = r275PE := by
      funext i j
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, r275_cell_succ, ih.2]
      exact r275_stepO i j
    refine ⟨h2, ?_⟩
    funext i j
    rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by ring, r275_cell_succ, h2]
    exact r275_stepE i j

/-- A sum over the window `[-(s+2), s+2]` of a function supported on `[-2, 2]`. -/
theorem r275_window (s : ℕ) (g : ℤ → ℕ) (hg : ∀ x : ℤ, (x < -2 ∨ 2 < x) → g x = 0) :
    ∑ i ∈ Finset.range (2 * (s + 2) + 1), g ((i : ℤ) - ((s + 2 : ℕ) : ℤ)) =
      g (-2) + g (-1) + g 0 + g 1 + g 2 := by
  rw [← Finset.sum_subset (s₁ := Finset.range (s + 5))
    (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    (fun x _ hx => by
      simp only [Finset.mem_range, not_lt] at hx
      exact hg _ (by push_cast; omega))]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun x hx => by
      simp only [Finset.mem_range] at hx
      exact hg _ (by push_cast; omega))]
  push_cast
  rw [show (s : ℤ) - (s + 2) = -2 by ring, show (s : ℤ) + 1 - (s + 2) = -1 by ring,
    show (s : ℤ) + 2 - (s + 2) = 0 by ring, show (s : ℤ) + 3 - (s + 2) = 1 by ring,
    show (s : ℤ) + 4 - (s + 2) = 2 by ring]
  ring

theorem r275_count (s : ℕ) :
    (∑ i ∈ Finset.range (2 * (s + 2) + 1), ∑ j ∈ Finset.range (2 * (s + 2) + 1),
      if r275PO ((i : ℤ) - ((s + 2 : ℕ) : ℤ)) ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) then 1 else 0) + 9 =
      (2 * (s + 2) + 1) * (2 * (s + 2) + 1) := by
  have hQ : (∑ i ∈ Finset.range (2 * (s + 2) + 1), ∑ j ∈ Finset.range (2 * (s + 2) + 1),
      if r275Q ((i : ℤ) - ((s + 2 : ℕ) : ℤ)) ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) then 1 else 0) = 9 := by
    have hrow : ∀ x : ℤ, (∑ j ∈ Finset.range (2 * (s + 2) + 1),
        if r275Q x ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) then 1 else 0) =
        (if r275Q x (-2) then 1 else 0) + (if r275Q x (-1) then 1 else 0) +
          (if r275Q x 0 then 1 else 0) + (if r275Q x 1 then 1 else 0) +
            (if r275Q x 2 then 1 else 0) := by
      intro x
      exact r275_window s (fun y => if r275Q x y then 1 else 0) (fun y hy => by
        have : r275Q x y = false := decide_eq_false (by omega)
        simp [this])
    rw [r275_window s (fun x => ∑ j ∈ Finset.range (2 * (s + 2) + 1),
        if r275Q x ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) then 1 else 0) (fun x hx => by
      apply Finset.sum_eq_zero
      intro j _
      have : r275Q x ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) = false := decide_eq_false (by omega)
      rw [this]
      all_goals decide)]
    simp only [hrow]
    decide
  rw [← hQ, ← Finset.sum_add_distrib]
  have h1 : ∀ i ∈ Finset.range (2 * (s + 2) + 1),
      ((∑ j ∈ Finset.range (2 * (s + 2) + 1),
        if r275PO ((i : ℤ) - ((s + 2 : ℕ) : ℤ)) ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) then 1 else 0) +
      ∑ j ∈ Finset.range (2 * (s + 2) + 1),
        if r275Q ((i : ℤ) - ((s + 2 : ℕ) : ℤ)) ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) then 1 else 0) =
      2 * (s + 2) + 1 := by
    intro i _
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ => by
      show ((if r275PO _ _ then 1 else 0) + (if r275Q _ _ then 1 else 0) : ℕ) = 1
      unfold r275PO
      cases r275Q ((i : ℤ) - ((s + 2 : ℕ) : ℤ)) ((j : ℤ) - ((s + 2 : ℕ) : ℤ)) <;> rfl)]
    simp
  rw [Finset.sum_congr rfl h1]
  simp

theorem r275_closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hp : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ (m + 2) - 1 = 2 * k + 3 := ⟨2 * 2 ^ m - 2, by omega⟩
  have hcnt : a (m + 2) + 9 = (2 * (2 * k + 3) + 1) * (2 * (2 * k + 3) + 1) := by
    unfold a onCount
    rw [hk, (r275_cell_periodic k).2, show 2 * k + 3 = (2 * k + 1) + 2 by ring]
    exact r275_count (2 * k + 1)
  have h2 : (2 : ℤ) ^ (m + 2) = 2 * k + 4 := by
    have : 2 ^ (m + 2) = 2 * k + 4 := by omega
    exact_mod_cast this
  have h4 : (4 : ℤ) ^ (m + 2) = (2 ^ (m + 2)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hc : ((a (m + 2) : ℕ) : ℤ) + 9 = (2 * (2 * k + 3) + 1) * (2 * (2 * k + 3) + 1) := by
    exact_mod_cast hcnt
  rw [h4, h2]
  linarith

theorem r275_a0 : a 0 = 1 := by decide

theorem r275_a1 : a 1 = 5 := by decide

theorem r275_closedQ (n : ℕ) (hn : 1 < n) : (a n : ℚ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 := by
  have h := r275_closed n hn
  exact_mod_cast h

theorem r275_rec (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 14 * (a (n - 2) : ℤ) + 8 * (a (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, r275_closed _ (by omega), r275_closed _ (by omega),
    r275_closed _ (by omega), r275_closed _ (by omega)]
  ring

open PowerSeries in
theorem r275_gf :
    A = (1 - 2 * X + 19 * X ^ 2 - 2 * X ^ 3 - 40 * X ^ 4) *
      ((1 - X) * (1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have hlhs : A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
      A - C (7 : ℚ) * (A * X ^ 1) + C (14 : ℚ) * (A * X ^ 2) - C (8 : ℚ) * (A * X ^ 3) := by
    simp only [map_ofNat]
    ring
  have hrhs : (1 - 2 * X + 19 * X ^ 2 - 2 * X ^ 3 - 40 * X ^ 4 : ℚ⟦X⟧) =
      C (1 : ℚ) - C (2 : ℚ) * X ^ 1 + C (19 : ℚ) * X ^ 2 - C (2 : ℚ) * X ^ 3 -
        C (40 : ℚ) * X ^ 4 := by
    simp only [map_ofNat, map_one]
    ring
  rw [hlhs, hrhs]
  ext k
  simp only [A, map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  rcases Nat.lt_or_ge k 5 with hk | hk
  · have v0 : (a 0 : ℚ) = 1 := by rw [r275_a0]; norm_num
    have v1 : (a 1 : ℚ) = 5 := by rw [r275_a1]; norm_num
    have v2 : (a 2 : ℚ) = 40 := by rw [r275_closedQ 2 (by norm_num)]; norm_num
    have v3 : (a 3 : ℚ) = 216 := by rw [r275_closedQ 3 (by norm_num)]; norm_num
    have v4 : (a 4 : ℚ) = 952 := by rw [r275_closedQ 4 (by norm_num)]; norm_num
    interval_cases k <;> simp only [v0, v1, v2, v3, v4, Nat.reduceSub, Nat.reduceLeDiff,
      Nat.one_le_ofNat, le_refl, if_true, if_false] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    simp only [show ¬ (j + 5 = 0) by omega, show 1 ≤ j + 5 by omega, show 2 ≤ j + 5 by omega,
      show 3 ≤ j + 5 by omega, show j + 5 - 1 = j + 4 by omega,
      show j + 5 - 2 = j + 3 by omega, show j + 5 - 3 = j + 2 by omega,
      if_true, if_false]
    rw [r275_closedQ (j + 5) (by omega), r275_closedQ (j + 4) (by omega),
      r275_closedQ (j + 3) (by omega), r275_closedQ (j + 2) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a271092.main :=
  ⟨OMA.Helpers.r275_closed, OMA.Helpers.r275_rec, OMA.Helpers.r275_gf⟩
-- Re-run after the statement or reduction merged upstream.
