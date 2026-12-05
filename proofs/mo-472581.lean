import OMAStatements.S_mo_472581
import Mathlib

open OMA.S_mo_472581

theorem OMA.solution : type_of% @OMA.S_mo_472581.main := by
  intro n k hn hk G hG E hE Q hQ hd hs f hf hi
  obtain ⟨s, hs, hsec⟩ := hs
  refine ⟨f ∘ s, (hE f hf).comp hs, ?_⟩
  intro x
  let y := s (fun i => Q i x)
  change f x = f y
  by_contra h
  have hp : 0 < |f x - f y| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨p, pe, pp, pi, ha⟩ := hd f hf hi {x,y}
    (by simp : ({x,y} : Set (Space n)).Finite).isCompact
    (|f x - f y| / 2) (by linarith)
  have hm := (hQ p).2 ⟨pe, pp, pi⟩
  let A : Subalgebra ℝ (Space n → ℝ) := {
    carrier := {u | u x = u y}
    algebraMap_mem' := fun _ => rfl
    mul_mem' := fun ha hb => congrArg₂ (· * ·) ha hb
    add_mem' := fun ha hb => congrArg₂ (· + ·) ha hb }
  have hle : Algebra.adjoin ℝ (Set.range Q) ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact (hsec x i).symm)
  have he : p x = p y := hle hm
  have hx := abs_lt.mp (ha x (by simp))
  have hy := abs_lt.mp (ha y (by simp))
  rcases le_total 0 (f x - f y) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hx hy
    linarith [hx.1, hy.2]
  · rw [abs_of_nonpos hneg] at hx hy
    linarith [hx.2, hy.1]
