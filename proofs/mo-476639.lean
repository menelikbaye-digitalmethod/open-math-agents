import OMAStatements.S_mo_476639
import Mathlib

private lemma dx (y : ℝ) : deriv (fun x : ℝ => 1 - x^2 - y^2) = fun x => -(2*x) := by
  funext x
  convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).sub (hasDerivAt_const x (y^2))).deriv using 1 <;> first | rfl | simp

private lemma dy (x : ℝ) : deriv (fun y : ℝ => 1 - x^2 - y^2) = fun y => -(2*y) := by
  funext y
  convert ((hasDerivAt_const y (1-x^2)).sub ((hasDerivAt_id y).pow 2)).deriv using 1 <;> first | rfl | simp

private lemma dd : deriv (fun x : ℝ => -(2*x)) = fun _ => -2 := by
  funext x
  convert (((hasDerivAt_id x).const_mul 2).neg).deriv using 1 <;> first | rfl | simp

theorem OMA.solution : type_of% @OMA.S_mo_476639.main := by
  refine ⟨?_, ?_, fun x y => 0, fun x y => 1 - x^2 - y^2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ h
    dsimp [OMA.S_mo_476639.principalSymbol]
    have hn : ξ.1 ≠ 0 ∨ ξ.2 ≠ 0 := by
      by_contra hh
      push_neg at hh
      exact h (Prod.ext hh.1 hh.2)
    rcases hn with hn | hn
    · have := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg ξ.2]
    · have := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg ξ.1]
  · exact ⟨1, by norm_num, by intro ξ; simp [OMA.S_mo_476639.principalSymbol]⟩
  · fun_prop
  · fun_prop
  · norm_num
  · intro x y h
    simp [OMA.S_mo_476639.L]
  · intro x y h
    simp only [OMA.S_mo_476639.L, dx, dy, dd]
    ring
  · intro x y h
    constructor
    · rfl
    · nlinarith
