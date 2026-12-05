import OMAStatements.S_mo_377849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377849.main := by
  intro T _ o D a law cmp u x y z t ht h1 hx hy
  let s := fun w : T => dist o w * dist o u * Real.cos (a w u)
  change s z ≤ (1-t)*s x + t*s y
  by_contra! h
  let b := s z - ((1-t)*s x + t*s y)
  have hb : 0 < b := sub_pos.mpr h
  let c := dist o z ^ 2 - ((1-t)*dist o x ^ 2 + t*dist o y ^ 2 - t*(1-t)*dist x y ^ 2)
  let r := (|c|+1)/b
  have hr : 0 ≤ r := div_nonneg (by positivity) hb.le
  have H := cmp x y z (D r u) t ht h1 hx hy
  rw [law x u r hr, law y u r hr, law z u r hr] at H
  have K : 2*r*b ≤ c := by dsimp [b,c,s]; linarith only [H]
  have E : r*b = |c|+1 := div_mul_cancel₀ _ hb.ne'
  linarith [abs_nonneg c, le_abs_self c]
