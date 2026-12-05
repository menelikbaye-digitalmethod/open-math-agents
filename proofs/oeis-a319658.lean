import OMAStatements.S_oeis_a319658
import Mathlib

open OMA.S_oeis_a319658
open PowerSeries

theorem state_succ (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 30 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

theorem outside : ∀ t : ℕ, ∀ i : ℤ, (i < -(t : ℤ) ∨ (t : ℤ) < i) → state t i = false := by
  intro t
  induction t with
  | zero =>
    intro i h
    simp only [state, decide_eq_false_iff_not]
    push_cast at h
    omega
  | succ t ih =>
    intro i h
    rw [state_succ]
    push_cast at h
    rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    decide

def cell (l : List Bool) (j : ℤ) : Bool := if j < 0 then false else l.getD j.toNat false

def stepF (l : List Bool) : List Bool :=
  (List.range 29).map fun k : ℕ => eca 30 (cell l ((k : ℤ) - 2)) (cell l ((k : ℤ) - 1)) (cell l k)

def v0 : List Bool := (List.range 29).map fun k => decide (k = 0)

def vec (t : ℕ) : List Bool := stepF^[t] v0

theorem get_stepF (l : List Bool) (j : ℤ) (h0 : 0 ≤ j) (h : j < 29) :
    cell (stepF l) j = eca 30 (cell l (j - 2)) (cell l (j - 1)) (cell l j) := by
  have hj : j.toNat < 29 := by omega
  rw [cell, if_neg (show ¬ j < 0 by omega)]
  simp only [stepF, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some, Int.toNat_of_nonneg h0]

theorem W_eq : ∀ t : ℕ, ∀ j : ℤ, j < 29 → state t (-(t : ℤ) + j) = cell (vec t) j := by
  intro t
  induction t with
  | zero =>
    intro j hj
    by_cases h0 : j < 0
    · rw [outside 0 _ (by left; push_cast; omega)]; simp [cell, h0]
    · simp only [vec, Function.iterate_zero, id, cell, h0, if_false, v0, state]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      by_cases hz : j = 0
      · subst hz; simp
      · have : j.toNat ≠ 0 := by omega
        simp [hz, this]
  | succ t ih =>
    intro j hj
    by_cases h0 : j < 0
    · rw [outside (t + 1) _ (by left; push_cast; omega)]; simp [cell, h0]
    · rw [vec, Function.iterate_succ_apply', ← vec, get_stepF _ _ (by omega) hj,
        ← ih (j - 2) (by omega), ← ih (j - 1) (by omega), ← ih j hj, state_succ]
      have e1 : -((t + 1 : ℕ) : ℤ) + j - 1 = -(t : ℤ) + (j - 2) := by push_cast; ring
      have e2 : -((t + 1 : ℕ) : ℤ) + j = -(t : ℤ) + (j - 1) := by push_cast; ring
      have e3 : -((t + 1 : ℕ) : ℤ) + j + 1 = -(t : ℤ) + j := by push_cast; ring
      rw [e1, e3, e2]

theorem period : vec 35 = vec 31 := by decide +kernel

theorem vec_red (t : ℕ) (h : 35 ≤ t) : vec t = vec (t - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 35 := ⟨t - 35, by omega⟩
  rw [show m + 35 - 4 = m + 31 by omega, vec, vec, Function.iterate_add_apply,
    Function.iterate_add_apply, ← vec, ← vec, period]

def runList (v : Bool) (l : List Bool) (L : ℕ) : Prop :=
  ∃ j < 29, j + L < 29 ∧ (∀ k < L, cell l ((j : ℤ) + k) = v) ∧
    cell l ((j : ℤ) - 1) = !v ∧ cell l ((j : ℤ) + L) = !v

theorem run_of_list (v : Bool) (t L : ℕ) (hL : 1 ≤ L) (h : runList v (vec t) L) : IsRun v t L := by
  obtain ⟨j, -, hjL, hk, h1, h2⟩ := h
  refine ⟨hL, -(t : ℤ) + j, ?_, ?_, ?_⟩
  · intro k hk'
    rw [show -(t : ℤ) + j + k = -(t : ℤ) + ((j : ℤ) + k) by ring, W_eq t _ (by omega)]
    exact hk k hk'
  · rw [show -(t : ℤ) + j - 1 = -(t : ℤ) + ((j : ℤ) - 1) by ring, W_eq t _ (by omega)]
    exact h1
  · rw [show -(t : ℤ) + j + L = -(t : ℤ) + ((j : ℤ) + L) by ring, W_eq t _ (by omega)]
    exact h2

theorem list_of_run (v : Bool) (t L : ℕ) (ht : t ≤ 13) (h : IsRun v t L) : runList v (vec t) L := by
  obtain ⟨hL, i, hk, h1, h2⟩ := h
  have hlo : -(t : ℤ) ≤ i := by
    by_contra hc
    cases v
    · rw [outside t (i - 1) (by left; omega)] at h1; simp at h1
    · have := hk 0 hL
      rw [outside t (i + ((0 : ℕ) : ℤ)) (by left; push_cast; omega)] at this; simp at this
  have hhi : i + L ≤ t + 1 := by
    by_contra hc
    cases v
    · rw [outside t (i + L) (by right; omega)] at h2; simp at h2
    · have := hk (L - 1) (by omega)
      rw [outside t (i + ((L - 1 : ℕ) : ℤ)) (by right; omega)] at this; simp at this
  have hj : (((i + t).toNat : ℕ) : ℤ) = i + t := Int.toNat_of_nonneg (by omega)
  refine ⟨(i + t).toNat, by omega, by omega, ?_, ?_, ?_⟩
  · intro k hk'
    rw [← W_eq t _ (by omega), hj, show -(t : ℤ) + (i + t + k) = i + k by ring]
    exact hk k hk'
  · rw [← W_eq t _ (by omega), hj, show -(t : ℤ) + (i + t - 1) = i - 1 by ring]
    exact h1
  · rw [← W_eq t _ (by omega), hj, show -(t : ℤ) + (i + t + L) = i + L by ring]
    exact h2

theorem sInf_eq_of (S : Set ℕ) (c : ℕ) (hc : c ∈ S) (hlt : ∀ L < c, L ∉ S) : sInf S = c :=
  le_antisymm (Nat.sInf_le hc) (le_csInf ⟨c, hc⟩ fun L hL => not_lt.1 fun h => hlt L h hL)

theorem big : ∀ t, 14 ≤ t → runList true (vec t) 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases h35 : t < 35
    · have key : ∀ s < 35, 14 ≤ s → runList true (vec s) 1 := by
        unfold runList; decide +kernel
      exact key t h35 ht
    · rw [vec_red t (by omega)]
      exact ih (t - 4) (by omega) (by omega)

theorem a_val (t c : ℕ) (ht : t ≤ 13) (hc1 : 1 ≤ c) (hc : runList true (vec t) c)
    (hlt : ∀ L < c, 1 ≤ L → ¬ runList true (vec t) L) :
    sInf {L : ℕ | IsRun true t L} = c := by
  refine sInf_eq_of _ c (run_of_list true t c hc1 hc) ?_
  intro L hL hS
  exact hlt L hL hS.1 (list_of_run true t L ht hS)

theorem a_big (n : ℕ) (h : 15 ≤ n) : a n = 1 := by
  unfold a
  exact sInf_eq_of _ 1 (run_of_list true (n - 1) 1 le_rfl (big (n - 1) (by omega)))
    (fun L hL hS => by have := hS.1; omega)

theorem vals : a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 1 ∧ a 4 = 2 ∧ a 5 = 1 ∧ a 6 = 2 ∧ a 7 = 1 ∧ a 8 = 2 ∧
    a 9 = 1 ∧ a 10 = 1 ∧ a 11 = 1 ∧ a 12 = 1 ∧ a 13 = 1 ∧ a 14 = 2 := by
  unfold a
  refine ⟨a_val 0 1 (by norm_num) le_rfl ?_ ?_, a_val 1 3 (by norm_num) (by norm_num) ?_ ?_,
    a_val 2 1 (by norm_num) le_rfl ?_ ?_, a_val 3 2 (by norm_num) (by norm_num) ?_ ?_,
    a_val 4 1 (by norm_num) le_rfl ?_ ?_, a_val 5 2 (by norm_num) (by norm_num) ?_ ?_,
    a_val 6 1 (by norm_num) le_rfl ?_ ?_, a_val 7 2 (by norm_num) (by norm_num) ?_ ?_,
    a_val 8 1 (by norm_num) le_rfl ?_ ?_, a_val 9 1 (by norm_num) le_rfl ?_ ?_,
    a_val 10 1 (by norm_num) le_rfl ?_ ?_, a_val 11 1 (by norm_num) le_rfl ?_ ?_,
    a_val 12 1 (by norm_num) le_rfl ?_ ?_, a_val 13 2 (by norm_num) (by norm_num) ?_ ?_⟩ <;>
    unfold runList <;> decide +kernel

theorem gf : mk (fun m => (a (m + 1) : ℤ)) * (1 - X) =
    1 + (2 * X + X ^ 3 + X ^ 5 + X ^ 7 + X ^ 13) * (1 - X) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩ := vals
  have hseries : mk (fun m => (a (m + 1) : ℤ)) =
      mk 1 + (2 : ℤ) • X + X ^ 3 + X ^ 5 + X ^ 7 + X ^ 13 := by
    ext n
    simp only [map_add, map_zsmul, smul_eq_mul, coeff_mk, coeff_X, coeff_X_pow, Pi.one_apply]
    by_cases h : 14 ≤ n
    · simp [a_big (n + 1) (by omega),
        show n ≠ 1 by omega, show n ≠ 3 by omega, show n ≠ 5 by omega,
        show n ≠ 7 by omega, show n ≠ 13 by omega]
    · interval_cases n <;> simp [v1, v2, v3, v4, v5, v6, v7, v8,
        v9, v10, v11, v12, v13, v14]
  rw [hseries]
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  rw [show (mk 1 : PowerSeries ℤ) + 2 * X + X ^ 3 + X ^ 5 + X ^ 7 + X ^ 13 =
      mk 1 + (2 * X + X ^ 3 + X ^ 5 + X ^ 7 + X ^ 13) by ring,
    add_mul, mk_one_mul_one_sub_eq_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a319658.main := ⟨gf, a_big⟩
