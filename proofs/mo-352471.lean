import OMAStatements.S_mo_352471
import Mathlib
open OMA.S_mo_352471 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352471.main := by
  have h : (L - 1)^2 = 0 := by
    have h' := AdjoinRoot.mk_self (f := (X - 1 : ℤ[X]) ^ 2)
    rw [map_pow, map_sub, map_one] at h'
    exact h'
  constructor
  · linear_combination h
  · intro he
    have hn : (L - 1) + (L - 1) = 0 := by linear_combination he - h
    let f : K →+* TrivSqZeroExt ℤ ℤ := AdjoinRoot.lift (Int.castRingHom _) (1 + TrivSqZeroExt.inr (1 : ℤ)) (by simp [pow_two])
    have hh := congrArg f hn
    simp [f, L, AdjoinRoot.lift_root] at hh
    have hs := congrArg TrivSqZeroExt.snd hh
    norm_num at hs
