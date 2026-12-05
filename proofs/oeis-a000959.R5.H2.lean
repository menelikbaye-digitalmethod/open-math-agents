import OMAReductions.R_oeis_a000959_R5
import Mathlib.Tactic

-- Step H2 of reduction oeis-a000959.R5: column one of the triangle is at most two
-- below depth 200. A finite computation on the first 202 terms of `b 2`.
-- Credit: @joe-salamy-2

open OMA.S_oeis_a000959

namespace OMA.R_oeis_a000959_R5_H2

-- Initial row `b 2 0, …, b 2 201`.
def initRow : List ℤ := (List.range 202).map (fun i => b 2 i)

-- One step of the difference triangle, on lists.
def drow (l : List ℤ) : List ℤ := l.zipWith (fun a c => |c - a|) l.tail

-- Row `t` of the triangle, computed by list iteration (linear, unlike `gilbreath`).
def rowIt : ℕ → List ℤ
  | 0 => initRow
  | t + 1 => drow (rowIt t)

set_option maxRecDepth 8000 in
lemma drow_length (l : List ℤ) : (drow l).length = l.length - 1 := by
  simp [drow]

set_option maxRecDepth 8000 in
lemma rowIt_length (t : ℕ) : (rowIt t).length = 202 - t := by
  induction t with
  | zero => simp [rowIt, initRow]
  | succ t ih => rw [rowIt, drow_length, ih]; omega

set_option maxRecDepth 8000 in
lemma drow_getD (l : List ℤ) (i : ℕ) (h : i + 1 < l.length) :
    (drow l).getD i 0 = |l.getD (i + 1) 0 - l.getD i 0| := by
  simp only [drow, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_tail,
    List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega : i < l.length)]
  simp

-- The list iteration computes `gilbreath`: the bound `i + t ≤ 200` keeps both indices in range.
set_option maxRecDepth 8000 in
lemma bridge (t i : ℕ) (h : i + t ≤ 200) : gilbreath (b 2) t i = (rowIt t).getD i 0 := by
  induction t generalizing i with
  | zero =>
    have hi : i < 202 := by omega
    simp only [rowIt, gilbreath, initRow]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  | succ t ih =>
    have h1 : i + 1 + t ≤ 200 := by omega
    have h2 : i + t ≤ 200 := by omega
    have hl := ih (i + 1) h1
    have hr := ih i h2
    have hlen : i + 1 < (rowIt t).length := by rw [rowIt_length]; omega
    change |gilbreath (b 2) t (i + 1) - gilbreath (b 2) t i| = (rowIt (t + 1)).getD i 0
    rw [rowIt, drow_getD _ _ hlen, hl, hr]

-- One decision procedure call evaluates the whole triangle once per depth.
set_option maxRecDepth 100000 in
lemma col1_decide : ∀ k ∈ List.range 200, k = 0 ∨ (rowIt k).getD 1 0 ≤ 2 := by decide

end OMA.R_oeis_a000959_R5_H2

theorem OMA.solution : OMA.R_oeis_a000959_R5.H2 := by
  intro t h1 h2
  have h := OMA.R_oeis_a000959_R5_H2.col1_decide t (List.mem_range.mpr h2)
  rcases h with h0 | h
  · omega
  · rw [OMA.R_oeis_a000959_R5_H2.bridge t 1 (by omega)]
    exact h
